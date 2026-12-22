//! A divergent result has a C void ABI. No FFI data value has type `!`.

use verum_ast::{FileId, ItemKind, Module, TypeKind};
use verum_compiler::phases::ffi_boundary::{
    Direction, FfiBoundaryValidator, FfiContext, Marshaller, validate_module_ffi,
};
use verum_fast_parser::{FastParser, Parser};

fn strict_functions(module: &Module) -> impl Iterator<Item = &verum_ast::ffi::FFIFunction> {
    module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::FFIBoundary(boundary) => Some(boundary.functions.iter()),
            _ => None,
        })
        .flatten()
}

#[test]
fn direct_never_results_and_callback_results_survive_both_validators() {
    let source = r#"
        extern "C" {
            fn terminate(code: Int) -> !;
            fn install(callback: fn(Int) -> !);
        }
        ffi Strict {
            @extern("C") fn stop(code: Int) -> !;
            @extern("C") fn on_stop(callback: fn(Int) -> !);
        }
    "#;
    let module = Parser::new(source).parse_module().unwrap();
    let checked = validate_module_ffi(&module, false);
    assert_eq!(checked.functions_validated, 4);
    assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
    let mut validator = FfiBoundaryValidator::new();
    assert_eq!(strict_functions(&module).count(), 2);
    for function in strict_functions(&module) {
        validator.validate_function(function).unwrap();
        let signature = &function.signature;
        let wrapper = Marshaller::new()
            .generate_wrapper(function, &signature.calling_convention)
            .unwrap();
        if function.name.as_str() == "stop" {
            let ty = &signature.return_type;
            assert!(matches!(ty.kind, TypeKind::Never));
            assert!(wrapper.wrapper_code.contains("Result<!, FFIError>"));
            assert!(wrapper.return_conversion.contains("panic("));
            for mode in [
                FfiContext::CallSite,
                FfiContext::ExternBlock,
                FfiContext::FfiBoundary,
            ] {
                validator
                    .validate_ffi_safe_type_with_context(ty, Direction::Output, "result", mode)
                    .unwrap();
                assert!(
                    validator
                        .validate_ffi_safe_type_with_context(ty, Direction::Input, "argument", mode)
                        .is_err()
                );
            }
        }
    }
}

#[test]
fn never_is_not_an_argument_or_nested_return_payload() {
    for signature in [
        "(item: !)",
        "(callback: fn(!) -> Int)",
        "(borrow: &!)",
        "() -> *const !",
        "() -> &unsafe !",
        "() -> [!; 3]",
        "() -> fn(Int) -> *mut !",
    ] {
        let source = format!(
            r#"
            extern "C" {{ fn wrong_extern{signature}; }}
            ffi Strict {{ @extern("C") fn wrong_strict{signature}; }}"#
        );
        let module = Parser::new(&source).parse_module().expect(&source);
        let checked = validate_module_ffi(&module, false);
        assert_eq!(checked.functions_validated, 2);
        assert_eq!(checked.diagnostics.len(), 2, "{source}");
        for (diag, symbol) in checked
            .diagnostics
            .iter()
            .zip(["wrong_extern", "wrong_strict"])
        {
            assert!(diag.is_error(), "{diag:?}");
            assert!(
                diag.message().contains(symbol) && diag.message().contains("never type"),
                "{diag:?}"
            );
        }
        let function = strict_functions(&module).next().unwrap();
        let errors = FfiBoundaryValidator::new()
            .validate_function(function)
            .unwrap_err();
        assert_eq!(errors.len(), 1);
        assert!(errors[0].message().contains("never type"), "{errors:?}");
    }
}

#[test]
fn ordinary_ffi_diagnostics_keep_the_symbol_source_location_and_severity() {
    let source = "extern {\n    fn uncertain(arg: [Int]);\n}\nffi Checked {\n    @extern(\"C\") fn refused() -> [Int];\n}";
    let file = FileId::new(5783);
    verum_common::span::register_source_file(file, "ffi_locations.vr", source);
    let module = FastParser::new().parse_module_str(source, file).unwrap();
    let checked = validate_module_ffi(&module, false);
    assert_eq!(checked.diagnostics.len(), 2);
    for (diag, (name, line)) in checked
        .diagnostics
        .iter()
        .zip([("uncertain", 2), ("refused", 5)])
    {
        assert!(diag.message().contains(name), "{diag:?}");
        assert!(!diag.message().contains("Regular {"));
        let span = diag.primary_span().unwrap();
        assert_eq!(span.file.as_str(), "ffi_locations.vr");
        assert_eq!(span.line, line);
        assert_eq!(
            span.column,
            source.lines().nth(line - 1).unwrap().find('[').unwrap() + 1
        );
    }
    assert!(checked.diagnostics[0].is_warning());
    assert!(checked.diagnostics[1].is_error());
}

#[test]
fn the_stdlib_termination_signatures_have_no_ffi_warnings() {
    let mut count = 0;
    for source in [
        include_str!("../../../core/base/env.vr"),
        include_str!("../../../core/sys/darwin/libsystem.vr"),
    ] {
        let module = Parser::new(source).parse_module().unwrap();
        for item in &module.items {
            if let ItemKind::ExternBlock(block) = &item.kind {
                count += block
                    .functions
                    .iter()
                    .filter(|function| {
                        function
                            .return_type
                            .as_ref()
                            .is_some_and(|ty| matches!(ty.kind, TypeKind::Never))
                    })
                    .count();
            }
        }
        let checked = validate_module_ffi(&module, false);
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
    }
    assert_eq!(count, 5);
}
