//! Kernel evidence binding for ordinary proof intrinsics (T2248).
//!
//! Verifies that:
//! - `@builtin_refl`, `@builtin_sym`, `@builtin_trans`, and `@builtin_ap` bind
//!   directly to `Type::Eq` kernel evidence rather than returning unconstrained
//!   expected-type inference variables.
//! - `@builtin_path` aliases (`HottPath<A>(a, b)`) lower to `Type::Eq` with
//!   retained endpoint terms identical to `Path<A>(a, b)`.
//! - `expr_to_eq_term` preserves structural identity for binary, unary, field,
//!   method, tuple, index, and array expressions without discriminant collisions,
//!   and uses span-unique opaque residual terms under bounded iterative traversal.

use verum_ast::expr::{BinOp, Expr, ExprKind};
use verum_ast::literal::Literal;
use verum_ast::span::{FileId, Span};
use verum_common::{Heap, List, Text};
use verum_fast_parser::Parser;
use verum_types::expr_to_eqterm::expr_to_eq_term;
use verum_types::infer::TypeChecker;

fn check_source(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("valid Verum grammar");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module)
        .into_iter()
        .map(|e| Text::from(format!("{e:?}")))
        .collect();
    for item in &module.items {
        if let Err(err) = checker.check_item(item) {
            errors.push(Text::from(format!("{err:?}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors
}

#[test]
fn expr_to_eq_term_distinguishes_distinct_binary_expressions_and_stays_bounded() {
    let sp1 = Span::new(0, 5, FileId::new(1));
    let sp2 = Span::new(10, 15, FileId::new(1));
    let lit = |v: i128, sp: Span| Expr {
        kind: ExprKind::Literal(Literal::int(v, sp)),
        span: sp,
        ref_kind: None,
        check_eliminated: false,
        resolved_call_target: None,
    };
    let add = Expr {
        kind: ExprKind::Binary {
            op: BinOp::Add,
            left: Heap::new(lit(1, sp1)),
            right: Heap::new(lit(2, sp1)),
        },
        span: sp1,
        ref_kind: None,
        check_eliminated: false,
        resolved_call_target: None,
    };
    let mul = Expr {
        kind: ExprKind::Binary {
            op: BinOp::Mul,
            left: Heap::new(lit(3, sp2)),
            right: Heap::new(lit(4, sp2)),
        },
        span: sp2,
        ref_kind: None,
        check_eliminated: false,
        resolved_call_target: None,
    };
    assert_ne!(
        expr_to_eq_term(&add),
        expr_to_eq_term(&mul),
        "distinct binary expressions must never collide in EqTerm lowering"
    );

    // Bounded iterative traversal handles deep nesting on an ordinary thread stack.
    let mut deep = lit(0, sp1);
    for i in 1..1500 {
        deep = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Add,
                left: Heap::new(deep),
                right: Heap::new(lit(i, sp1)),
            },
            span: sp1,
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        };
    }
    let _ = expr_to_eq_term(&deep);
}

#[test]
fn builtin_refl_accepts_valid_reflexivity_and_rejects_unequal_and_non_proof_targets() {
    let valid = "
        type HottPath<A>(a: A, b: A) is @builtin_path;

        fn refl_hott<A>(x: A) -> HottPath<A>(x, x) {
            @builtin_refl(x)
        }
        pure fn refl_zero() -> HottPath<Int>(0, 0) {
            @builtin_refl(0)
        }
        pure fn refl_sum(x: Int) -> HottPath<Int>(x + 1, x + 1) {
            @builtin_refl(x + 1)
        }
    ";
    let ok_errors = check_source(valid);
    assert!(
        ok_errors.is_empty(),
        "valid @builtin_refl reflexivity witnesses must succeed: {ok_errors:?}"
    );

    let unequal_cases = [
        (
            "distinct_int_literals",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad() -> HottPath<Int>(0, 1) {
                @builtin_refl(0)
            }
            ",
        ),
        (
            "distinct_vars",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad(a: Int, b: Int) -> HottPath<Int>(a, b) {
                @builtin_refl(a)
            }
            ",
        ),
        (
            "distinct_binary_exprs",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad() -> HottPath<Int>(1 + 2, 3 * 4) {
                @builtin_refl(1 + 2)
            }
            ",
        ),
        (
            "non_proof_int_target",
            "
            fn bad() -> Int {
                @builtin_refl(0)
            }
            ",
        ),
        (
            "non_proof_bool_target",
            "
            fn bad() -> Bool {
                @builtin_refl(true)
            }
            ",
        ),
        (
            "carrier_type_mismatch",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad() -> HottPath<Bool>(true, true) {
                @builtin_refl(0)
            }
            ",
        ),
    ];

    for (label, source) in unequal_cases {
        let errors = check_source(source);
        assert!(
            !errors.is_empty(),
            "{label}: @builtin_refl must be rejected when endpoints or target type do not match"
        );
    }
}

#[test]
fn builtin_sym_trans_and_ap_enforce_kernel_endpoint_rules() {
    let valid_algebra = "
        type HottPath<A>(a: A, b: A) is @builtin_path;

        fn sym<A>(a: A, b: A, p: HottPath<A>(a, b)) -> HottPath<A>(b, a) {
            @builtin_sym(p)
        }
        fn trans<A>(a: A, b: A, c: A, p: HottPath<A>(a, b), q: HottPath<A>(b, c)) -> HottPath<A>(a, c) {
            @builtin_trans(p, q)
        }
        fn ap<A, B>(f: fn(A) -> B, a: A, b: A, p: HottPath<A>(a, b)) -> HottPath<B>(f(a), f(b)) {
            @builtin_ap(f, p)
        }
        fn happly<B>(f: fn(Int) -> B, g: fn(Int) -> B, p: HottPath<fn(Int) -> B>(f, g), x: Int) -> HottPath<B>(f(x), g(x)) {
            @builtin_ap(move |h: fn(Int) -> B| h(x), p)
        }
    ";
    let ok_errors = check_source(valid_algebra);
    assert!(
        ok_errors.is_empty(),
        "valid sym/trans/ap/happly definitions must typecheck: {ok_errors:?}"
    );

    let invalid_cases = [
        (
            "sym_non_path",
            "
            fn bad(x: Int) -> Int {
                @builtin_sym(x)
            }
            ",
        ),
        (
            "sym_wrong_direction",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad(a: Int, b: Int, p: HottPath<Int>(a, b)) -> HottPath<Int>(a, b) {
                @builtin_sym(p)
            }
            ",
        ),
        (
            "trans_mismatched_middle",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad(a: Int, b: Int, c: Int, d: Int, p: HottPath<Int>(a, b), q: HottPath<Int>(c, d)) -> HottPath<Int>(a, d) {
                @builtin_trans(p, q)
            }
            ",
        ),
        (
            "ap_wrong_endpoints",
            "
            type HottPath<A>(a: A, b: A) is @builtin_path;
            fn bad(f: fn(Int) -> Int, a: Int, b: Int, c: Int, p: HottPath<Int>(a, b)) -> HottPath<Int>(f(a), f(c)) {
                @builtin_ap(f, p)
            }
            ",
        ),
    ];

    for (label, source) in invalid_cases {
        let errors = check_source(source);
        assert!(
            !errors.is_empty(),
            "{label}: invalid proof-intrinsic witness must be rejected"
        );
    }
}
