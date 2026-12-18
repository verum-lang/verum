//! The backend type, constructor and mutable accessor use one target-selected
//! mount. Rendering also requires the selected backend's escape and I/O methods.

use verum_ast::cfg::CfgEvaluator;
use verum_ast::decl::{FunctionDecl, ImplItemKind, ImplKind, MountTreeKind, ProtocolItemKind};
use verum_ast::pretty::format_type;
use verum_ast::{FunctionParamKind, ItemKind, Module, TypeDeclBody, TypeKind};
use verum_fast_parser::Parser;

fn parse(src: &str) -> Module {
    Parser::new(src).parse_module().unwrap()
}

fn check_signature(required: &FunctionDecl, actual: &FunctionDecl) {
    assert!(actual.body.is_some(), "{}", actual.name.as_str());
    assert_eq!(required.params.len(), actual.params.len());
    for (left, right) in required.params.iter().zip(actual.params.iter()) {
        match (&left.kind, &right.kind) {
            (
                FunctionParamKind::Regular { ty: a, .. },
                FunctionParamKind::Regular { ty: b, .. },
            ) => assert_eq!(format_type(a), format_type(b)),
            (a, b) => assert_eq!(a, b),
        }
    }
    assert_eq!(
        required.return_type.as_ref().map(format_type),
        actual.return_type.as_ref().map(format_type)
    );
}

fn check_protocol(
    cfg: &CfgEvaluator,
    declaration: &Module,
    name: &str,
    backend: &Module,
    owner: &str,
) {
    let methods = declaration
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Type(t) if t.name.as_str() == name => match &t.body {
                TypeDeclBody::Protocol(p) => Some(&p.items),
                _ => None,
            },
            ItemKind::Protocol(p) if p.name.as_str() == name => Some(&p.items),
            _ => None,
        })
        .unwrap();
    let mut count = 0;
    for method in methods {
        let ProtocolItemKind::Function {
            decl,
            default_impl: None,
        } = &method.kind
        else {
            continue;
        };
        let mut found = backend
            .items
            .iter()
            .filter(|item| cfg.should_include_item(item))
            .filter_map(|item| {
                let ItemKind::Impl(implementation) = &item.kind else {
                    return None;
                };
                let ImplKind::Protocol {
                    protocol, for_type, ..
                } = &implementation.kind
                else {
                    return None;
                };
                (protocol.to_string() == name && format_type(for_type).as_str() == owner)
                    .then_some(implementation)
            })
            .flat_map(|block| block.items.iter())
            .filter_map(|item| match &item.kind {
                ImplItemKind::Function(f)
                    if cfg.should_include(&item.attributes)
                        && f.name.as_str() == decl.name.as_str() =>
                {
                    Some(f)
                }
                _ => None,
            });
        let actual = found
            .next()
            .unwrap_or_else(|| panic!("{owner} is missing {name}.{}", decl.name.as_str()));
        check_signature(decl, actual);
        assert!(found.next().is_none());
        count += 1;
    }
    assert!(count > 0, "empty {name}");
}

#[test]
fn renderer_selects_only_supported_native_backends() {
    let frame = parse(include_str!("../../../core/term/render/frame.vr"));
    let io = parse(include_str!("../../../core/io/protocols.vr"));
    let raw = parse(include_str!("../../../core/term/raw/mod.vr"));
    let escape = parse(include_str!("../../../core/term/raw/escape.vr"));
    let win = parse(include_str!("../../../core/term/raw/wincon.vr"));
    let posix = parse(include_str!("../../../core/term/raw/termios.vr"));
    for (triple, provider, owner, backend) in [
        ("x86_64-pc-windows-msvc", "wincon", "WindowsTerminal", &win),
        (
            "x86_64-unknown-linux-gnu",
            "termios",
            "PosixTerminal",
            &posix,
        ),
        ("aarch64-apple-darwin", "termios", "PosixTerminal", &posix),
        ("x86_64-unknown-freebsd", "", "", &posix),
    ] {
        let cfg = CfgEvaluator::for_target(triple);
        let active = frame
            .items
            .iter()
            .filter(|item| cfg.should_include_item(item));
        let mut mounts = active.clone().filter_map(|item| {
            let ItemKind::Mount(m) = &item.kind else {
                return None;
            };
            let alias = m.tree.alias.as_ref().or(m.alias.as_ref())?;
            if alias.as_str() != "TerminalBackend" {
                return None;
            }
            let MountTreeKind::Path(p) = &m.tree.kind else {
                panic!("expected a single backend")
            };
            Some(p.to_string().replace("::", "."))
        });
        if owner.is_empty() {
            assert_eq!(
                mounts.next(),
                None,
                "{triple} must not substitute the host backend"
            );
            continue;
        }
        assert_eq!(
            mounts.next(),
            Some(format!("super.super.raw.{provider}.{owner}")),
            "{triple}"
        );
        assert_eq!(mounts.next(), None);
        let header = backend
            .file_header_index()
            .expect("backend module declaration");
        assert!(cfg.should_include_item(&backend.items[header]));
        let mut fields = 0;
        let mut accessors = 0;
        for item in active {
            match &item.kind {
                ItemKind::Type(t) if t.name.as_str() == "Terminal" => {
                    let TypeDeclBody::Record(record) = &t.body else {
                        panic!("terminal record")
                    };
                    for f in record.iter().filter(|f| {
                        f.name.as_str() == "backend" && cfg.should_include(&f.attributes)
                    }) {
                        assert_eq!(format_type(&f.ty).as_str(), "TerminalBackend");
                        fields += 1;
                    }
                }
                ItemKind::Impl(block) if matches!(&block.kind,ImplKind::Inherent(t) if format_type(t).as_str()=="Terminal") => {
                    for method in &block.items {
                        let ImplItemKind::Function(f) = &method.kind else {
                            continue;
                        };
                        if f.name.as_str() == "backend_mut"
                            && cfg.should_include(&method.attributes)
                        {
                            let TypeKind::Reference {
                                mutable: true,
                                inner,
                            } = &f.return_type.as_ref().unwrap().kind
                            else {
                                panic!("mutable reference")
                            };
                            assert_eq!(format_type(inner).as_str(), "TerminalBackend");
                            accessors += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        assert_eq!((fields, accessors), (1, 1), "{triple}");
        for (module, protocol) in [
            (&io, "Read"),
            (&io, "Write"),
            (&raw, "RawTerminal"),
            (&escape, "EscapeWriter"),
        ] {
            check_protocol(&cfg, module, protocol, backend, owner);
        }
    }
}
