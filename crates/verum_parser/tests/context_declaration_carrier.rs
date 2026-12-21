//! Differential verification that the actual lossless IDE parser
//! (`LosslessParser` / `EventBasedParser` + `AstSink`) matches `FastParser`
//! identically on protocol and context-protocol declarations, preserving exact
//! AST carriers, spans, `FileId`, lossless source text, and truthful diagnostics
//! (T2539).

use verum_ast::cfg::{CfgEvaluator, TargetConfig};
use verum_ast::{FileId, ItemKind, TypeDeclBody, decl::ProtocolItemKind};
use verum_fast_parser::FastParser;
use verum_parser::{EventBasedParser, LosslessParser};

fn assert_lossless_matches_compiler(source: &str, file_id: FileId) {
    let fast = FastParser::new()
        .parse_module_str(source, file_id)
        .unwrap_or_else(|errs| panic!("FastParser unexpectedly failed on:\n{source}\nerrors: {errs:?}"));
    let lossless = LosslessParser::new().parse(source, file_id);
    assert!(
        lossless.ok(),
        "LosslessParser reported errors on valid source:\n{source}\nerrors: {:?}",
        lossless.errors
    );
    assert_eq!(lossless.text(), source, "lossless CST round-trip mismatch");
    assert_eq!(
        lossless.module.items.len(),
        fast.items.len(),
        "item count mismatch on:\n{source}"
    );
    for (idx, (got, expected)) in lossless
        .module
        .items
        .iter()
        .zip(fast.items.iter())
        .enumerate()
    {
        assert_eq!(
            got, expected,
            "AST mismatch at item {idx} on:\n{source}"
        );
    }
}

#[test]
fn lossless_context_protocol_matches_compiler_with_cfg_generics_where_and_contexts() {
    let source = r#"
        @cfg(target_os = "linux")
        public context protocol Port<T: Bound, N: meta Int> extends Base<T>
            where type T: Clone, meta N > 0 {
            type Output;
            fn read(&self, value: T) -> Self.Output using [Clock];
        }
    "#;
    let file_id = FileId::new(7);
    assert_lossless_matches_compiler(source, file_id);

    let lossless = LosslessParser::new().parse(source, file_id);
    let item = &lossless.module.items[0];
    let ItemKind::Type(declaration) = &item.kind else {
        panic!("protocols must enter canonical ItemKind::Type");
    };
    assert!(matches!(declaration.visibility, verum_ast::Visibility::Public));
    assert_eq!(declaration.name.as_str(), "Port");
    assert_eq!(declaration.name.span.file_id, file_id);
    assert_eq!(
        source.get(declaration.name.span.start as usize..declaration.name.span.end as usize),
        Some("Port")
    );
    assert_eq!(declaration.generics.len(), 2);
    assert_eq!(declaration.attributes.len(), 1);
    assert!(item.attributes.is_empty());
    let TypeDeclBody::Protocol(body) = &declaration.body else {
        panic!("expected TypeDeclBody::Protocol");
    };
    assert!(body.is_context);
    assert_eq!(body.extends.len(), 1);
    assert_eq!(body.generic_where_clause.as_ref().unwrap().predicates.len(), 1);
    assert_eq!(declaration.meta_where_clause.as_ref().unwrap().predicates.len(), 1);
    assert!(matches!(body.items[0].kind, ProtocolItemKind::Type { .. }));
    let ProtocolItemKind::Function { decl: method, .. } = &body.items[1].kind else {
        panic!("expected protocol method");
    };
    assert_eq!(method.params.len(), 2);
    assert_eq!(method.contexts.len(), 1);

    for (triple, included) in [
        ("x86_64-unknown-linux-gnu", true),
        ("aarch64-apple-darwin", false),
    ] {
        let cfg = CfgEvaluator::with_config(TargetConfig::for_target(triple));
        assert_eq!(cfg.should_include_item(item), included);
    }

    // EventBasedParser::parse_item must also preserve lossless text without error.
    let single = EventBasedParser::parse_item(source.trim());
    assert!(single.ok(), "{:?}", single.errors);
    assert_eq!(single.text(), source.trim());
}

#[test]
fn lossless_type_is_protocol_forms_and_restricted_visibility_match_compiler() {
    let cases = [
        r#"
            public(in cog.net) context type Port<T, N: meta Int> is protocol extends Base<T>
                where type T: Clone {
                type Item<U>: Eq = Maybe<U> where U: Clone;
                const LIMIT: Int;
                default fn ping(&self) -> Int { 1 }
            } where meta N > 0;
        "#,
        r#"
            protocol Plain {
                type Output;
                fn get(&self) -> Self.Output;
            }
        "#,
        r#"
            type Printable is protocol {
                fn show(&self) -> Text;
            };
        "#,
        r#"
            unsafe type TrustedLen is protocol {
                fn exact_len(&self) -> Int;
            };
        "#,
        r#"
            // Leading unicode comment: проверка протоколов
            @cfg(target_os = "macos")
            @deprecated("use NewPort")
            public(cog) protocol Stacked<A> extends First + Second {
                fn call(&self, x: A) -> A;
            }
        "#,
    ];

    for (i, source) in cases.iter().enumerate() {
        assert_lossless_matches_compiler(source, FileId::new((i + 11) as u32));
    }

    // Adjacent non-protocol record control: protocol parsing must not steal
    // or corrupt a following `type PlainRecord is { ... };` declaration.
    let adjacent = r#"
        public context protocol Service {
            fn handle(&self);
        }
        type PlainRecord is { x: Int, y: Int };
    "#;
    let file_id = FileId::new(19);
    let fast = FastParser::new().parse_module_str(adjacent, file_id).unwrap();
    let lossless = LosslessParser::new().parse(adjacent, file_id);
    assert!(lossless.ok(), "{:?}", lossless.errors);
    assert_eq!(lossless.text(), adjacent);
    assert_eq!(lossless.module.items.len(), 2);
    assert_eq!(lossless.module.items[0], fast.items[0]);
    let ItemKind::Type(rec) = &lossless.module.items[1].kind else {
        panic!("expected adjacent PlainRecord");
    };
    assert_eq!(rec.name.as_str(), "PlainRecord");
    assert!(matches!(rec.body, TypeDeclBody::Record(ref fields) if fields.len() == 2));
}

#[test]
fn lossless_invalid_and_incomplete_protocols_report_truthful_errors_and_preserve_text() {
    let bad_cases = [
        (
            "context type without protocol",
            "context type Bad is { x: Int };",
            false,
        ),
        (
            "missing opening brace",
            "protocol MissingBrace fn foo(&self);",
            false,
        ),
        (
            "malformed protocol member with trailing valid item",
            "protocol BadMember { type A = ; fn ok(&self); }\nfn after() -> Int { 73 }",
            true,
        ),
        (
            "incomplete protocol at EOF",
            "public context protocol Partial { type Out",
            false,
        ),
    ];

    for (label, source, expect_trailing_fn) in bad_cases {
        let file_id = FileId::new(23);
        assert!(
            FastParser::new().parse_module_str(source, file_id).is_err(),
            "{label}: FastParser must reject invalid source"
        );
        let lossless = LosslessParser::new().parse(source, file_id);
        assert!(
            !lossless.ok(),
            "{label}: LosslessParser must report errors on invalid source"
        );
        assert_eq!(
            lossless.text(),
            source,
            "{label}: lossless text must remain verbatim on error"
        );
        for err in &lossless.errors {
            assert_eq!(
                err.span.file_id, file_id,
                "{label}: error span must preserve caller FileId"
            );
        }
        assert!(
            !lossless
                .module
                .items
                .iter()
                .any(|item| matches!(&item.kind, ItemKind::Type(_))),
            "{label}: must not fabricate a valid Type item from broken protocol syntax: {:?}",
            lossless.module.items
        );
        if expect_trailing_fn {
            assert!(
                lossless.module.items.iter().any(|item| matches!(
                    &item.kind,
                    ItemKind::Function(f) if f.name.as_str() == "after"
                )),
                "{label}: following valid item `fn after` must survive recovery: {:?}",
                lossless.module.items
            );
        }
    }
}
