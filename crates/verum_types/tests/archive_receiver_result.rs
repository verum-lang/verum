//! Declaration-only import of a generic receiver-result requirement.
use std::sync::Arc;
use verum_ast::{FileId, FunctionDecl, ItemKind, Module};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{TypeChecker, core_metadata::*};

fn parse(source: &str, file: u32) -> Module {
    FastParser::new()
        .parse_module_str(source, FileId::new(file))
        .expect("grammar")
}
fn checked_provider(source: &str) -> (Module, List<Text>) {
    let mut modules = registry("");
    let input_id = modules.allocate_id();
    let file = FileId::new(input_id.as_u32());
    let mut input = parse(source, input_id.as_u32());
    let path = ModulePath::from_str("test.plan");
    let mut info = ModuleInfo::new(input_id, path.clone(), input.clone(), file, source.into());
    info.exports = extract_exports_from_module(&input, input_id, &path).unwrap();
    modules.register(info);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_cog("test");
    checker.set_current_module_path("test.plan");
    checker.set_module_registry_direct(modules);
    let mut errors = checker.prepare_module_declarations(&input);
    for item in &input.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    let mut diagnostics: List<Text> = errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| format!("{} {error}", error.to_diagnostic().code().unwrap_or("?")).into())
        .collect();
    diagnostics.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| format!("{d:?}").into()),
    );
    checker.commit_resolved_call_targets(&mut input);
    (input, diagnostics)
}

fn header(source: &str) -> FunctionDecl {
    let (input, errors) = checked_provider(source);
    assert!(errors.is_empty(), "invalid declaring module: {errors:?}");
    let function = input
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Function(function) if function.name.name.as_str() == "make" => Some(function),
            _ => None,
        })
        .expect("public factory");
    let h = verum_ast::source_signature::capture_source_signature(function, false).unwrap();
    assert!(h.body.is_none());
    h
}
fn descriptor(source: FunctionDecl) -> FunctionDescriptor {
    FunctionDescriptor {
        name: "make".into(),
        module_path: "test.plan".into(),
        origin_module_path: None,
        source_signature: Some(source.into()),
        generic_params: List::new(),
        params: List::from_single(ParamDescriptor {
            name: "value".into(),
            ty: "T".into(),
            declared_ty: "T".into(),
            has_default: false,
            default_literal: None,
        }),
        return_type: "async fn()->T".into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: None,
        impl_generic_names: List::new(),
        is_const: false,
        decl_span: None,
        is_public: true,
        explicit_type_param_ids: None,
    }
}
fn registry(consumer: &str) -> ModuleRegistry {
    let mut reg = ModuleRegistry::new();
    for (name, src) in [
        (
            "test.bound",
            "public type Duplicate is protocol {fn duplicate(&self)->Self;};",
        ),
        ("test.usecase", consumer),
    ] {
        let id = reg.allocate_id();
        let file = FileId::new(id.as_u32());
        let tree = FastParser::new()
            .parse_module_str(src, file)
            .expect("source");
        let name = ModulePath::from_str(name);
        let exports = extract_exports_from_module(&tree, id, &name).unwrap();
        let mut info = ModuleInfo::new(id, name, tree, file, src.into());
        info.exports = exports;
        reg.register(info);
    }
    reg
}
fn check(header: &FunctionDecl, right: &str, eager: bool, alias: bool) -> List<Text> {
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    metadata
        .functions
        .insert("test.plan.make".into(), descriptor(header.clone()));
    let bytes = encode_metadata(&metadata).expect("encode public sidecar");
    let decoded = Arc::new(decode_metadata(&bytes).expect("reopen public sidecar"));
    let use_factory = if alias {
        "let factory:async fn(Row)->async fn()->Row = test.plan.make; factory(r)"
    } else {
        "test.plan.make(r)"
    };
    let src=format!("mount test.bound.Duplicate; type Row is {{ptr:&Int, value:Int}};
        implement Duplicate for Row {{fn duplicate(&self)->Self {{Row{{ptr:{right},value:self.value}}}}}}
        fn build(source:&Int)->async fn()->Row {{let r=Row{{ptr:source,value:7}}; {use_factory}}}");
    let reg = registry(&src);
    let own = reg.get_by_path("test.usecase").unwrap();
    assert!(reg.get_by_path("test.plan").is_none());
    let mut checker = if eager {
        TypeChecker::new_with_core_eager(decoded)
    } else {
        let mut c = TypeChecker::with_minimal_context();
        c.set_core_metadata(decoded);
        c
    };
    checker.register_primitives();
    checker.set_current_cog("test");
    checker.set_current_module_path("test.usecase");
    checker.set_module_registry_direct(reg);
    let mut errs: List<Text> = checker
        .prepare_module_declarations(&own.ast)
        .iter()
        .map(|e| format!("{} {e}", e.to_diagnostic().code().unwrap_or("?")).into())
        .collect();
    for item in &own.ast.items {
        if let Err(e) = checker.check_item(item) {
            errs.push(format!("{} {e}", e.to_diagnostic().code().unwrap_or("?")).into());
        }
    }
    errs.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{} {e}", e.to_diagnostic().code().unwrap_or("?")))),
    );
    errs.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errs
}
#[test]
fn a_separately_loaded_generic_factory_checks_its_selected_receiver() {
    let source = "public fn make<T:test.bound.Duplicate>(value:T)->async fn()->T {move || -> T {value.duplicate()}}";
    check_factory(&header(source));
}

#[test]
fn generic_forwarders_republish_the_selected_receiver_for_an_independent_import() {
    let source = "
        fn capture<A:test.bound.Duplicate>(item:A)->async fn()->A {move || -> A {item.duplicate()}}
        fn relay<B:test.bound.Duplicate>(other:B)->async fn()->B {capture(other)}
        public fn make<T:test.bound.Duplicate>(value:T)->async fn()->T {relay(value)}
    ";
    check_factory(&header(source));
}

#[test]
fn a_method_result_does_not_authorize_another_borrow_of_the_capture() {
    let source = "public fn make<T:test.bound.Duplicate>(value:T)->async fn()->(T,&T) {
        move || -> (T,&T) { (value.duplicate(),&value) }
    }";
    let (module, errors) = checked_provider(source);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("E312") && e.contains("value")),
        "{errors:?}"
    );
    for item in &module.items {
        if let ItemKind::Function(function) = &item.kind {
            assert!(verum_ast::source_signature::checked_receiver_results(function).is_none());
        }
    }
}

#[test]
fn a_checked_empty_condition_is_distinct_from_an_unchecked_generic_header() {
    let source = "public fn make<T:test.bound.Duplicate>(value:T)->T {value}";
    let checked = header(source);
    assert_eq!(
        verum_ast::source_signature::checked_receiver_results(&checked),
        Some([].as_slice())
    );
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    metadata
        .functions
        .insert("test.plan.make".into(), descriptor(checked));
    assert!(decode_metadata(&encode_metadata(&metadata).unwrap()).is_ok());
    let parsed = parse(source, 1);
    let ItemKind::Function(raw) = &parsed.items[0].kind else {
        panic!("function")
    };
    let unchecked = verum_ast::source_signature::capture_source_signature(raw, false).unwrap();
    metadata
        .functions
        .insert("test.plan.make".into(), descriptor(unchecked));
    assert!(
        encode_metadata(&metadata)
            .unwrap_err()
            .contains("receiver-result")
    );
}

fn check_factory(declaration: &FunctionDecl) {
    let conditions = verum_ast::source_signature::checked_receiver_results(declaration)
        .expect("only a checked body owns the header");
    assert_eq!(
        conditions.len(),
        1,
        "a checked factory must publish its own selection"
    );
    assert_eq!(conditions[0].parameter, 0);
    assert_eq!(conditions[0].protocol.as_str(), "test.bound.Duplicate");
    assert_eq!(conditions[0].method.as_str(), "duplicate");
    for eager in [false, true] {
        for alias in [false, true] {
            let legal = check(declaration, "self.ptr", eager, alias);
            assert!(legal.is_empty(), "eager={eager}, alias={alias}: {legal:?}");
            let refused = check(declaration, "&self.value", eager, alias);
            assert!(
                refused
                    .iter()
                    .any(|e| e.contains("E312") && e.contains("duplicate")),
                "eager={eager}, alias={alias}: {refused:?}"
            );
        }
    }
}
