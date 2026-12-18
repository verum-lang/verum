//! The engine and its platform implementations must agree about who can
//! lend an operation's destination buffer. A single operation is transferred.
#![cfg(feature = "codegen")]
use verum_ast::{
    FunctionParamKind, ItemKind, TypeDeclBody,
    decl::{FunctionDecl, ImplItemKind, ImplKind, ProtocolItemKind},
    ty::TypeKind,
};
use verum_fast_parser::Parser;

fn source(relative: &str) -> verum_ast::Module {
    let core = std::env::var_os("VERUM_TEST_CFG_CORE")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../core"));
    Parser::new(&std::fs::read_to_string(core.join(relative)).unwrap())
        .parse_module()
        .unwrap()
}

fn submission<'a>(methods: impl Iterator<Item = &'a FunctionDecl>) {
    let mut batch = 0;
    let mut single = 0;
    for method in methods {
        if !matches!(method.name.as_str(), "submit" | "submit_one") {
            continue;
        }
        assert!(matches!(
            method.params[0].kind,
            FunctionParamKind::SelfRefMut
        ));
        let FunctionParamKind::Regular { ty, .. } = &method.params[1].kind else {
            panic!("missing operation")
        };
        if method.name.as_str() == "submit_one" {
            single += 1;
            assert!(matches!(&ty.kind, TypeKind::Path(path) if path.to_string()=="CompletionOp"));
            continue;
        }
        batch += 1;
        let TypeKind::Reference {
            mutable: true,
            inner,
        } = &ty.kind
        else {
            panic!("batch must be exclusive")
        };
        let TypeKind::Slice(item) = &inner.kind else {
            panic!("expected slice")
        };
        let TypeKind::Tuple(pair) = &item.kind else {
            panic!("expected operation and tag")
        };
        assert_eq!(pair.len(), 2);
        assert!(matches!(&pair[0].kind, TypeKind::Path(path) if path.to_string()=="CompletionOp"));
        assert!(matches!(&pair[1].kind, TypeKind::Path(path) if path.to_string()=="UInt64"));
    }
    assert_eq!((batch, single), (1, 1));
}

#[test]
fn engine_and_platform_drivers_agree_on_exclusive_batches() {
    let engine = source("sys/io_engine.vr");
    let protocol = engine
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Type(decl) if decl.name.as_str() == "IOEngine" => match &decl.body {
                TypeDeclBody::Protocol(body) => Some(body),
                _ => None,
            },
            _ => None,
        })
        .unwrap();
    submission(protocol.items.iter().filter_map(|item| match &item.kind {
        ProtocolItemKind::Function { decl, .. } => Some(decl),
        _ => None,
    }));
    for (file, expected) in [
        ("sys/linux/io.vr", 3),
        ("sys/darwin/io.vr", 2),
        ("sys/windows/io.vr", 2),
    ] {
        let module = source(file);
        let mut drivers = 0;
        for item in &module.items {
            let ItemKind::Impl(implementation) = &item.kind else {
                continue;
            };
            if !matches!(&implementation.kind,ImplKind::Protocol {protocol,..} if protocol.to_string()=="IOEngine")
            {
                continue;
            }
            submission(
                implementation
                    .items
                    .iter()
                    .filter_map(|item| match &item.kind {
                        ImplItemKind::Function(method) => Some(method),
                        _ => None,
                    }),
            );
            drivers += 1;
        }
        assert_eq!(drivers, expected, "{file}");
    }
}
