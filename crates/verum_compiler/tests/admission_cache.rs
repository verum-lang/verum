//! Integration tests for persistent `.vadm` source-admission cache (T5639 / M2D).

use verum_ast::decl::FunctionBody;
use verum_ast::expr::{ReferenceKind, ResolvedCallTarget};
use verum_ast::span::{FileId, Span};
use verum_ast::stmt::{ContextMethodSelection, ContextProviderSelection, StmtKind};
use verum_ast::visitor::{Visitor, walk_expr, walk_stmt};
use verum_ast::{Expr, ItemKind, Module, Stmt, Type, TypeKind};
use verum_common::{Heap, List, Text};
use verum_compiler::phases::admission_cache::{
    AdmissionPhaseFlags, compute_admission_key, compute_graph_interface_digest,
    load_admitted_module, save_admitted_module,
};
use verum_fast_parser::Parser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeCheckMetrics;

fn parse_module(source: &str, file_id: FileId) -> Module {
    let mut module = Parser::new(source).parse_module().expect("parse module");
    module.file_id = file_id;
    module
}

fn default_flags() -> AdmissionPhaseFlags {
    AdmissionPhaseFlags {
        target_triple_or_cfg: "test-target".into(),
        has_stdlib_metadata: false,
        cubical_enabled: true,
        dependent_enabled: true,
        higher_kinded_enabled: true,
        universe_poly_enabled: false,
        coinductive_enabled: true,
        quotient_enabled: true,
        instance_search_enabled: true,
        coherence_check_depth: 16,
        protocol_resolution_strategy: "most_specific".into(),
        protocol_blanket_impls: true,
        protocol_coherence_mode: "strict".into(),
        protocol_higher_kinded_protocols: false,
        protocol_generic_associated_types: false,
    }
}

fn build_registry(entries: &[(&str, FileId, &Module)]) -> ModuleRegistry {
    let mut reg = ModuleRegistry::new();
    for (owner, file_id, module) in entries {
        let id = reg.allocate_id();
        let path = ModulePath::from_str(owner);
        let mut info = ModuleInfo::new(id, path.clone(), (*module).clone(), *file_id, Text::new());
        info.exports = extract_exports_from_module(module, id, &path).expect("extract exports");
        reg.register(info);
    }
    reg
}

fn stamp_expr(expr: &mut Expr, counter: &mut usize) {
    let idx = *counter;
    *counter += 1;
    match idx % 4 {
        0 => {
            expr.ref_kind = Some(ReferenceKind::Checked);
            expr.check_eliminated = true;
            expr.resolved_call_target = Some(ResolvedCallTarget::ValueCopy);
        }
        1 => {
            expr.ref_kind = Some(ReferenceKind::Managed);
            expr.check_eliminated = false;
            expr.resolved_call_target = Some(ResolvedCallTarget::StaticCall {
                qualified_name: Text::from("Alpha.compute"),
                source_method: Some((Text::from("Alpha"), Span::new(1, 5, FileId::new(1)))),
                type_prefix_receiver: true,
                resolver_pinned: true,
            });
        }
        2 => {
            expr.ref_kind = Some(ReferenceKind::Unsafe);
            expr.check_eliminated = true;
            expr.resolved_call_target = Some(ResolvedCallTarget::VariantCtor {
                tag: 7,
                parent_type_name: Some(Text::from("Outcome")),
            });
        }
        _ => {}
    }
    verum_ast::visit_mut::each_child_expr_mut(expr, &mut |child| stamp_expr(child, counter));
}

fn stamp_module_sidecars(module: &mut Module) -> (usize, usize) {
    let mut expr_count = 0usize;
    let mut provide_count = 0usize;
    for item in module.items.iter_mut() {
        if let ItemKind::Function(decl) = &mut item.kind
            && let Some(FunctionBody::Block(block)) = &mut decl.body
        {
            for stmt in block.stmts.iter_mut() {
                match &mut stmt.kind {
                    StmtKind::Provide { value, .. } | StmtKind::ProvideScope { value, .. } => {
                        provide_count += 1;
                        let mut methods = List::new();
                        methods.push(ContextMethodSelection {
                            member: Text::from("log"),
                            owner: Text::from("ConsoleLogger"),
                            span: Span::new(10, 20, FileId::new(1)),
                        });
                        value.selected = Some(Heap::new(ContextProviderSelection {
                            context: Text::from("Logger"),
                            receiver: Type::new(TypeKind::Int, Span::new(0, 3, FileId::new(1))),
                            methods,
                        }));
                        stamp_expr(&mut *value, &mut expr_count);
                    }
                    StmtKind::Let { value: Some(v), .. } => stamp_expr(v, &mut expr_count),
                    StmtKind::Expr { expr, .. } => stamp_expr(expr, &mut expr_count),
                    _ => {}
                }
            }
            if let Some(tail) = block.expr.as_deref_mut() {
                stamp_expr(tail, &mut expr_count);
            }
        }
    }
    (expr_count, provide_count)
}

struct CollectSidecars {
    expr_fields: Vec<(Option<ReferenceKind>, bool, Option<ResolvedCallTarget>)>,
    provide_fields: Vec<Option<ContextProviderSelection>>,
}

impl Visitor for CollectSidecars {
    fn visit_expr(&mut self, expr: &Expr) {
        self.expr_fields.push((
            expr.ref_kind,
            expr.check_eliminated,
            expr.resolved_call_target.clone(),
        ));
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Provide { value, .. } | StmtKind::ProvideScope { value, .. } = &stmt.kind
        {
            self.provide_fields
                .push(value.selected.as_deref().cloned());
        }
        walk_stmt(self, stmt);
    }
}

#[test]
fn vadm_roundtrip_preserves_all_serde_skip_sidecars_and_rejects_corruption() {
    let src = r#"
        fn helper(x: Int) -> Int {
            provide Logger = 42;
            let y = x + 1;
            y
        }
    "#;
    let file_id = FileId::new(3);
    let mut module = parse_module(src, file_id);
    let (expr_count, provide_count) = stamp_module_sidecars(&mut module);
    assert!(expr_count >= 3, "expected multiple expressions");
    assert_eq!(provide_count, 1, "expected provide statement");

    let mut expected = CollectSidecars {
        expr_fields: Vec::new(),
        provide_fields: Vec::new(),
    };
    for item in &module.items {
        expected.visit_item(item);
    }

    let reg = build_registry(&[("cog.alpha", file_id, &module)]);
    let graph_digest = compute_graph_interface_digest(&reg);
    let flags = default_flags();
    let key = compute_admission_key("cog.alpha", &module, &graph_digest, &flags)
        .expect("compute admission key");

    let metrics = TypeCheckMetrics {
        synth_count: 11,
        check_count: 22,
        unify_count: 33,
        time_us: 444,
        refinement_checks: 5,
        protocol_checks: 6,
        metadata_impl_index_entries: 7,
        metadata_impl_candidates: 8,
    };

    let dir = tempfile::tempdir().expect("tempdir");
    save_admitted_module(dir.path(), &key, &module, &metrics);

    let (loaded, loaded_metrics) =
        load_admitted_module(dir.path(), &key).expect("expected warm .vadm cache hit");
    assert_eq!(loaded.file_id, file_id);
    assert_eq!(loaded_metrics.synth_count, 11);
    assert_eq!(loaded_metrics.protocol_checks, 6);

    let mut actual = CollectSidecars {
        expr_fields: Vec::new(),
        provide_fields: Vec::new(),
    };
    for item in &loaded.items {
        actual.visit_item(item);
    }
    assert_eq!(actual.expr_fields, expected.expr_fields);
    assert_eq!(actual.provide_fields, expected.provide_fields);

    // Corrupting a single byte must fail MAC verification and degrade to a miss.
    let cache_file = dir.path().join(format!("{}.vadm", key.to_hex()));
    let mut bytes = std::fs::read(&cache_file).expect("read .vadm");
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0xff;
    std::fs::write(&cache_file, &bytes).expect("write corrupted .vadm");
    assert!(
        load_admitted_module(dir.path(), &key).is_none(),
        "corrupted .vadm must fail MAC check"
    );
}

#[test]
fn graph_interface_digest_ignores_ordinary_body_edits_but_invalidates_on_signature_or_effect_change()
{
    let a_v1 = parse_module(
        "public fn compute(x: Int) -> Int { let y = x + 1; y }",
        FileId::new(1),
    );
    let a_v2_body_only = parse_module(
        "// extra comment\npublic fn compute(x: Int) -> Int {\n    let z = x * 2;\n    z\n}",
        FileId::new(1),
    );
    let a_v3_sig_change = parse_module(
        "public fn compute(x: Int, y: Int) -> Int { x + y }",
        FileId::new(1),
    );
    let a_v4_cleanup_effect = parse_module(
        "public fn compute(x: Int) -> Int { defer { let _ = x; }; x }",
        FileId::new(1),
    );
    let b = parse_module("public fn consumer() -> Int { 0 }", FileId::new(2));

    let d1 = compute_graph_interface_digest(&build_registry(&[
        ("cog.a", FileId::new(1), &a_v1),
        ("cog.b", FileId::new(2), &b),
    ]));
    let d2 = compute_graph_interface_digest(&build_registry(&[
        ("cog.a", FileId::new(1), &a_v2_body_only),
        ("cog.b", FileId::new(2), &b),
    ]));
    let d3 = compute_graph_interface_digest(&build_registry(&[
        ("cog.a", FileId::new(1), &a_v3_sig_change),
        ("cog.b", FileId::new(2), &b),
    ]));
    let d4 = compute_graph_interface_digest(&build_registry(&[
        ("cog.a", FileId::new(1), &a_v4_cleanup_effect),
        ("cog.b", FileId::new(2), &b),
    ]));

    assert_eq!(
        d1, d2,
        "ordinary body/comment edit in module A must keep graph digest invariant for module B"
    );
    assert_ne!(
        d1, d3,
        "signature edit in module A must invalidate graph digest"
    );
    assert_ne!(
        d1, d4,
        "scope-cleanup effect change in module A must invalidate graph digest"
    );
    assert!(matches!(a_v1.items[0].kind, ItemKind::Function(_)));
}
