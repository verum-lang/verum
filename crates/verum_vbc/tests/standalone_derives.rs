#![cfg(feature = "codegen")]

use verum_ast::cfg::{CfgEvaluator, TargetConfig};
use verum_ast::{ItemKind, Module};
use verum_fast_parser::Parser;
use verum_vbc::VbcModule;
use verum_vbc::codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, VbcCodegen};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::source::derives::{SourceDeriveError, expand_source_derives};
use verum_vbc::source::select_members;

const TARGET: &str = "aarch64-apple-darwin";

fn compile(module: &Module) -> CodegenResult<VbcModule> {
    let root = tempfile::tempdir().unwrap();
    let entry = root.path().join("protocols.vr");
    VbcCodegen::with_config(
        CodegenConfig::new("core.base.protocols")
            .with_target(TargetConfig::for_target(TARGET))
            .with_validation()
            .with_strict_codegen(),
    )
    .compile_module_with_mounts(
        module,
        entry.to_str().unwrap(),
        root.path().to_str().unwrap(),
    )
}

#[test]
fn standalone_clone_calls_the_payload_implementation_exactly_once() {
    let source = r#"
        @no_implicit_prelude module core.base.protocols;
        public type Clone is protocol { fn clone(@noescape &self) -> Self; };
        type Stamp is { n: Int };
        implement Clone for Stamp { fn clone(&self) -> Stamp { Stamp { n: self.n + 7 } } }
        @derive(Clone)
        type Envelope is {
            item: Stamp,
            @cfg(target_os = "windows") @clone(invalid) hidden: Int,
        };
        fn probe() -> Int {
            let original = Envelope { item: Stamp { n: 35 } };
            let result = original.clone();
            result.item.n
        }
    "#;
    let mut ast = Parser::new(source).parse_module().unwrap();
    let raw = compile(&ast).unwrap();
    select_members(&mut ast.items, &CfgEvaluator::for_target(TARGET)).unwrap();
    expand_source_derives(&mut ast.items, true).unwrap();
    let prepared = compile(&ast).unwrap();

    for module in [raw, prepared] {
        let entry = module
            .find_function_by_name("core.base.protocols.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(42));
    }
}

#[test]
fn duplicate_requests_are_rejected_on_selected_mounted_types() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("mod.vr"), "module core;").unwrap();
    std::fs::write(
        root.path().join("parcel.vr"),
        "@no_implicit_prelude module core.parcel; @derive(Clone, Clone) public type Parcel is ();",
    )
    .unwrap();
    let entry = root.path().join("client.vr");
    let module = Parser::new("@no_implicit_prelude module client; mount core.parcel.Parcel;")
        .parse_module()
        .unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("client"))
        .compile_module_with_mounts(
            &module,
            entry.to_str().unwrap(),
            root.path().to_str().unwrap(),
        )
        .unwrap_err();
    assert!(matches!(
        error.kind,
        CodegenErrorKind::InvalidSourceSignature(_)
    ));
    assert!(
        error.to_string().contains("duplicate `@derive(Clone)`"),
        "{error}"
    );
    assert_ne!(error.span.unwrap().file_id, module.file_id);
}

#[test]
fn expansion_consumes_only_selected_generators_and_preserves_other_attributes() {
    let mut module = Parser::new("@derive(Clone, Debug) type Sample is { value: Int };")
        .parse_module()
        .unwrap();
    let before = module.clone();
    let error = expand_source_derives(&mut module.items, false).unwrap_err();
    assert!(matches!(error, SourceDeriveError::Disabled { .. }));
    assert_eq!(module, before);

    expand_source_derives(&mut module.items, true).unwrap();
    assert_eq!(module.items.len(), 2);
    let ItemKind::Type(decl) = &module.items[0].kind else {
        panic!("lost type")
    };
    let args = decl
        .attributes
        .iter()
        .find(|attr| attr.is_named("derive"))
        .unwrap()
        .args
        .as_ref()
        .unwrap();
    assert_eq!(args.len(), 1);
    let verum_ast::ExprKind::Path(path) = &args[0].kind else {
        panic!("lost argument")
    };
    assert_eq!(path.as_ident().unwrap().as_str(), "Debug");
    assert!(matches!(module.items[1].kind, ItemKind::Impl(_)));

    let prepared = module.clone();
    expand_source_derives(&mut module.items, true).unwrap();
    assert_eq!(module, prepared);
}
