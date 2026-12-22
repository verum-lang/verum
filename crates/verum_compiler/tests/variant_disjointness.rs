//! Local finite sums contribute one compact disjointness constraint per solver.
use verum_ast::decl::TypeDecl;
use verum_ast::ty::{Path, PathSegment};
use verum_ast::{BinOp, Expr, ExprKind, Ident, ItemKind, Span};
use verum_common::{Heap, List};
use verum_fast_parser::Parser;
use verum_smt::Context;
use verum_smt::proof_search::{FiniteVariant, ProofGoal, ProofSearchEngine};

fn declaration(source: &str) -> TypeDecl {
    let module = Parser::new(source).parse_module().unwrap();
    let ItemKind::Type(td) = &module.items[0].kind else {
        panic!("expected type declaration")
    };
    td.clone()
}

fn compare(owner: &str, left: &str, op: BinOp, right: &str) -> Expr {
    let span = Span::dummy();
    let ctor = |name: &str| {
        let path = Path::new(
            List::from_iter([
                PathSegment::Name(Ident::new(owner, span)),
                PathSegment::Name(Ident::new(name, span)),
            ]),
            span,
        );
        Heap::new(Expr::new(ExprKind::Path(path), span))
    };
    Expr::new(
        ExprKind::Binary {
            op,
            left: ctor(left),
            right: ctor(right),
        },
        span,
    )
}

#[test]
fn fresh_solvers_keep_the_local_domain_without_pairwise_ast_axioms() {
    let context = Context::new();
    for count in [2, 256, 1024] {
        let mut source = verum_common::Text::from("type Token is T0");
        for index in 1..count {
            source.push_str(&format!(" | T{index}"));
        }
        source.push(';');
        let token = FiniteVariant::from_declaration(&declaration(&source)).unwrap();
        assert_eq!(token.constructors().len(), count);
        let mut engine = ProofSearchEngine::new();
        engine.register_local_variant(&token);
        assert!(engine.module_axioms().is_empty());
        let last = format!("T{}", count - 1);
        let unequal = ProofGoal::new(compare("Token", "T0", BinOp::Ne, &last));
        let equal = ProofGoal::new(compare("Token", "T0", BinOp::Eq, &last));
        assert!(
            engine
                .try_smt_discharge(&context, &unequal)
                .unwrap()
                .is_some()
        );
        assert!(!engine.sat_decide(&context, &equal.goal).unwrap().0);
        assert!(
            engine
                .try_smt_discharge(&context, &equal)
                .unwrap()
                .is_none()
        );
        assert!(
            engine
                .try_smt_discharge(&context, &unequal)
                .unwrap()
                .is_some()
        );
    }
}

#[test]
fn replacing_names_never_transfers_local_constructor_facts() {
    let context = Context::new();
    let local = FiniteVariant::from_declaration(&declaration("type Local is A | B;")).unwrap();
    let mut engine = ProofSearchEngine::new();
    engine.register_local_variant(&local);
    engine.register_variant_type("Other".into(), vec!["A".into(), "B".into()]);
    let other = ProofGoal::new(compare("Other", "A", BinOp::Ne, "B"));
    assert!(
        engine
            .try_smt_discharge(&context, &other)
            .unwrap()
            .is_none()
    );
    let distinct = ProofGoal::new(compare("Local", "A", BinOp::Ne, "B"));
    assert!(
        engine
            .try_smt_discharge(&context, &distinct)
            .unwrap()
            .is_some()
    );
    engine.register_variant_type("Local".into(), vec!["A".into(), "B".into()]);
    assert!(
        engine
            .try_smt_discharge(&context, &distinct)
            .unwrap()
            .is_none()
    );
    engine.register_variant_type("Local".into(), vec!["A".into(), "A".into()]);
    let impossible = ProofGoal::new(compare("Local", "A", BinOp::Ne, "A"));
    assert!(
        engine
            .try_smt_discharge(&context, &impossible)
            .unwrap()
            .is_none()
    );
}

#[test]
fn data_and_duplicate_constructors_do_not_supply_finite_evidence() {
    for source in ["type Payload is A | B(Int64);", "type Generic<T> is A | B;"] {
        assert!(FiniteVariant::from_declaration(&declaration(source)).is_none());
    }
    let mut td = declaration("type Local is A | B;");
    let verum_ast::decl::TypeDeclBody::Variant(variants) = &mut td.body else {
        unreachable!()
    };
    let duplicate = variants[0].name.clone();
    variants[1].name = duplicate;
    assert!(FiniteVariant::from_declaration(&td).is_none());
}

#[test]
fn coverage_of_a_large_odd_domain_preserves_every_case_at_logarithmic_depth() {
    use verum_common::Text;
    use verum_compiler::phases::proof_verification::variant_exhaustiveness_hypotheses;

    let module = Parser::new("theorem h(x: Token) ensures x == x proof by auto;")
        .parse_module()
        .unwrap();
    let ItemKind::Theorem(theorem) = &module.items[0].kind else {
        panic!("expected a theorem")
    };
    for size in [1usize, 3, 1025] {
        let names = (0..size).map(|i| Text::from(format!("T{i}"))).collect();
        let variants = [(Text::from("Token"), names)].into_iter().collect();
        let coverage = variant_exhaustiveness_hypotheses(theorem, &variants);
        assert_eq!(coverage.len(), 1);
        let mut pending = List::new();
        pending.push((&coverage[0], 0u32));
        let mut visited = 0;
        while let Some((term, depth)) = pending.pop() {
            assert!(depth <= size.next_power_of_two().ilog2());
            match &term.kind {
                ExprKind::Binary {
                    op: BinOp::Or,
                    left,
                    right,
                } => {
                    pending.push((right, depth + 1));
                    pending.push((left, depth + 1));
                }
                ExprKind::Binary {
                    op: BinOp::Eq,
                    right,
                    ..
                } => {
                    let ExprKind::Path(path) = &right.kind else {
                        panic!("expected a path")
                    };
                    let PathSegment::Name(ctor) = &path.segments[1] else {
                        panic!("expected a constructor")
                    };
                    assert_eq!(ctor.name.as_str(), format!("T{visited}"));
                    visited += 1;
                }
                _ => panic!("unexpected coverage formula"),
            }
        }
        assert_eq!(visited, size);
    }
}
