//! A facade may be represented only by named public mounts in the sidecar.
#![cfg(feature = "codegen")]
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenError, VbcCodegen},
};

fn consume(edges: &[(&str, &str)]) -> Result<VbcModule, CodegenError> {
    let mut config = CodegenConfig::new("app");
    config.strict_codegen = true;
    let mut consumer = VbcCodegen::with_config(config);
    consumer.initialize();
    for (written, target) in edges {
        consumer.retain_nominal_reexport(written, target);
    }
    for (name, source) in [
        (
            "first",
            "module first; public type Ticket is { number: Int };",
        ),
        (
            "second",
            "module second; public type Ticket is { code: Bool };",
        ),
        ("hidden", "module hidden; type Ticket is { value: Int };"),
    ] {
        let provider = Parser::new(source).parse_module().unwrap();
        let unit = VbcCodegen::with_config(CodegenConfig::new(name))
            .compile_module(&provider)
            .unwrap();
        consumer.import_archive_module_types(&unit);
    }
    let user =
        Parser::new("module app; mount api.Pass; public fn keep(ticket: Pass) -> Pass { ticket }")
            .parse_module()
            .unwrap();
    consumer.collect_unit_declarations(&[&user])?;
    consumer.resolve_pending_imports();
    consumer.compile_module_items(&user)?;
    consumer.finalize_module()
}

#[test]
fn renamed_mounts_keep_the_terminal_type_and_convergent_paths() {
    let module = consume(&[
        ("api.Pass", "relay.Ticket"),
        ("relay.Ticket", "first.Ticket"),
        ("api.Pass", "first.Ticket"),
    ])
    .unwrap();
    let keep = module
        .get_function(module.find_function_by_name("app.keep").unwrap())
        .unwrap();
    let verum_vbc::TypeRef::Concrete(id) = &keep.return_type else {
        panic!("lost declaration: {:?}", keep.return_type)
    };
    let ty = module.get_type(*id).unwrap();
    assert_eq!(
        ty.origin_module.and_then(|owner| module.get_string(owner)),
        Some("first")
    );
    assert_eq!(module.get_string(ty.name), Some("Ticket"));
}

#[test]
fn unrelated_leaf_names_cannot_complete_unavailable_or_ambiguous_mounts() {
    for edges in [
        [
            ("api.Pass", "missing.Ticket"),
            ("other.Pass", "first.Ticket"),
        ],
        [("api.Pass", "relay.Ticket"), ("relay.Ticket", "api.Pass")],
        [
            ("api.Pass", "hidden.Ticket"),
            ("other.Pass", "second.Ticket"),
        ],
        [("api.Pass", "first.Ticket"), ("api.Pass", "second.Ticket")],
    ] {
        for pair in [edges, [edges[1], edges[0]]] {
            let err = consume(&pair).expect_err("invalid facade");
            assert!(err.to_string().contains("Pass"), "{pair:?}: {err}");
        }
    }
}
