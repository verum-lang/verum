use verum_ast::{ExprKind, FileId, ItemKind};
use verum_fast_parser::VerumParser;

fn with_ordinary_stack<F: FnOnce() + Send + 'static>(f: F) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn boundary_1000_nested_blocks_and_unclosed_braces_fail_bounded_with_span() {
    with_ordinary_stack(|| {
        let parser = VerumParser::new();

        // Exact shape of adversarial_fuzz::boundary_1000_nested_blocks
        let mut src = String::with_capacity(2048);
        src.push_str("fn deep() {\n");
        for _ in 0..1000 {
            src.push('{');
        }
        for _ in 0..1000 {
            src.push('}');
        }
        src.push_str("\n}\n");
        let errors = parser
            .parse_module_str(&src, FileId::new(0))
            .expect_err("1000 nested blocks must hit recursion cap cleanly");
        assert!(
            errors.iter().any(|e| e.to_string().contains("Maximum nesting depth")),
            "expected Maximum nesting depth diagnostic, got: {errors:?}"
        );
        assert!(
            !errors.iter().any(|e| e.to_string().contains("unclosed")),
            "balanced nested blocks must not emit spurious unclosed-block error: {errors:?}"
        );
        let depth_err = errors
            .iter()
            .find(|e| e.to_string().contains("Maximum nesting depth"))
            .unwrap();
        assert!(
            depth_err.span.start > 11 && depth_err.span.end > depth_err.span.start,
            "expected span pointing inside the opening brace run, got {:?}",
            depth_err.span
        );

        // 256 unclosed braces
        let mut unclosed = String::from("fn main() ");
        for _ in 0..256 {
            unclosed.push('{');
        }
        let errors = parser
            .parse_module_str(&unclosed, FileId::new(0))
            .expect_err("256 unclosed braces must fail cleanly");
        assert!(
            errors.iter().any(|e| e.to_string().contains("Maximum nesting depth")),
            "expected Maximum nesting depth diagnostic, got: {errors:?}"
        );
        let depth_err = errors
            .iter()
            .find(|e| e.to_string().contains("Maximum nesting depth"))
            .unwrap();
        assert!(
            depth_err.span.start >= 10 && depth_err.span.end > depth_err.span.start,
            "expected non-zero brace span, got {:?}",
            depth_err.span
        );
    });
}

#[test]
fn valid_deep_nested_blocks_preserve_exact_ast_and_spans() {
    with_ordinary_stack(|| {
        let parser = VerumParser::new();

        for depth in [1usize, 16, 64, 120] {
            let src = format!(
                "fn deep() -> Int {{ {} 42 {} }}",
                "{".repeat(depth),
                "}".repeat(depth)
            );
            let module = parser
                .parse_module_str(&src, FileId::new(0))
                .unwrap_or_else(|e| panic!("depth {depth} should parse: {e:?}"));
            assert_eq!(module.items.len(), 1);
            let ItemKind::Function(ref func) = module.items[0].kind else {
                panic!("expected function");
            };
            let Some(verum_ast::decl::FunctionBody::Block(ref outer)) = func.body else {
                panic!("expected function block body");
            };
            let mut cur_block = outer;
            for level in 0..depth {
                let bspan = cur_block.span;
                assert_eq!(
                    &src[bspan.start as usize..bspan.start as usize + 1],
                    "{",
                    "level {level} open brace span mismatch"
                );
                assert_eq!(
                    &src[bspan.end as usize - 1..bspan.end as usize],
                    "}",
                    "level {level} close brace span mismatch"
                );
                assert!(cur_block.stmts.is_empty());
                let Some(ref tail) = cur_block.expr else {
                    panic!("expected tail expr at level {level}");
                };
                let ExprKind::Block(ref inner) = tail.kind else {
                    panic!("expected nested block at level {level}, got {:?}", tail.kind);
                };
                cur_block = inner;
            }
            let Some(ref leaf) = cur_block.expr else {
                panic!("expected trailing literal 42");
            };
            assert!(matches!(leaf.kind, ExprKind::Literal(_)));
        }

        // Regression guard against O(2^N) speculative brace re-parsing:
        // depth 25 would have exceeded 1_000_000 ops previously.
        let expr_src = format!("{} 1 {}", "{ ".repeat(25), " }".repeat(25));
        let parsed = parser
            .parse_expr_str(&expr_src, FileId::new(0))
            .expect("depth-25 brace expression must parse in linear time");
        assert!(matches!(parsed.kind, ExprKind::Block(_)));
    });
}

#[test]
fn normal_block_map_set_and_continuation_semantics_preserved() {
    with_ordinary_stack(|| {
        let parser = VerumParser::new();

        // Map, set, comprehension, closure, and keyword-key disambiguation
        for (src, check_kind) in [
            ("{}", "map"),
            ("{ \"a\": 1 }", "map"),
            ("{ 1, 2 }", "set"),
            ("{ { 1: 2 }, { 3: 4 } }", "set"),
            ("{ { 1, 2 }: 3 }", "map"),
            ("{ { 1 } + 2: 3 }", "map"),
            ("{ k: v for (k, v) in xs }", "map_comp"),
            ("{ |x: Int| x }", "block"),
            ("{ |x, y| x + y }", "block"),
            ("{ context: 1 }", "map"),
            ("{ fn(x: Int) -> x, fn(y: Int) -> y }", "set"),
        ] {
            let expr = parser
                .parse_expr_str(src, FileId::new(0))
                .unwrap_or_else(|e| panic!("failed on {src}: {e:?}"));
            match check_kind {
                "map" => assert!(matches!(expr.kind, ExprKind::MapLiteral { .. }), "{src} => {:?}", expr.kind),
                "set" => assert!(matches!(expr.kind, ExprKind::SetLiteral { .. }), "{src} => {:?}", expr.kind),
                "map_comp" => assert!(matches!(expr.kind, ExprKind::MapComprehension { .. }), "{src} => {:?}", expr.kind),
                "block" => assert!(matches!(expr.kind, ExprKind::Block(_)), "{src} => {:?}", expr.kind),
                _ => unreachable!(),
            }
        }

        // Attributes on trailing nested block must stay in stmts, not tail expr
        let attr_mod = parser
            .parse_module_str("fn f() { @cfg(linux) { { 1 } } }", FileId::new(0))
            .expect("attributed nested block");
        let ItemKind::Function(ref func) = attr_mod.items[0].kind else {
            panic!("expected fn");
        };
        let Some(verum_ast::decl::FunctionBody::Block(ref body)) = func.body else {
            panic!("expected body");
        };
        assert_eq!(body.stmts.len(), 1);
        assert!(body.expr.is_none());
        assert_eq!(body.stmts[0].attributes.len(), 1);

        // Binary/postfix continuations & statement-block non-continuation
        for src in [
            "fn f() -> Int { { { 1 } } + { { 2 } } }",
            "fn f(x: List<Int>) -> Int { { { x } }.len() }",
            "fn f() -> (Int, Int) { { let x = 1; } (1, 2) }",
            "fn f(p: &mut Int) { unsafe { let a = 1; } *p = 1; }",
        ] {
            parser
                .parse_module_str(src, FileId::new(0))
                .unwrap_or_else(|e| panic!("failed on {src}: {e:?}"));
        }
    });
}

#[test]
fn nested_block_flavors_and_long_else_if_chains_stay_bounded() {
    with_ordinary_stack(|| {
        let parser = VerumParser::new();

        for prefix in ["unsafe ", "async ", "meta ", "ghost "] {
            let valid = format!(
                "fn f() {{ {} 1 {} }}",
                format!("{prefix}{{ ").repeat(100),
                " }".repeat(100)
            );
            parser
                .parse_module_str(&valid, FileId::new(0))
                .unwrap_or_else(|e| panic!("{prefix}depth 100 failed: {e:?}"));

            let too_deep = format!(
                "fn f() {{ {} 1 {} }}",
                format!("{prefix}{{ ").repeat(150),
                " }".repeat(150)
            );
            let errs = parser
                .parse_module_str(&too_deep, FileId::new(0))
                .expect_err("depth 150 must fail cleanly");
            assert!(
                errs.iter().any(|e| e.to_string().contains("Maximum nesting depth")),
                "{prefix}expected depth cap: {errs:?}"
            );
        }

        // 500-branch else-if chain must parse iteratively without stack overflow
        let mut chain = String::from("fn ladder(x: Int) -> Int {\n    if x == 0 { 0 }");
        for i in 1..500 {
            chain.push_str(&format!(" else if x == {i} {{ {i} }}"));
        }
        chain.push_str(" else { 500 }\n}\n");
        let parsed = parser
            .parse_module_str(&chain, FileId::new(0))
            .expect("500-branch else-if chain must parse iteratively");
        assert_eq!(parsed.items.len(), 1);

        // Deeply nested parens and control-flow/provide blocks on ordinary 2 MiB stack
        let parens_ok = format!("{}1{}", "(".repeat(120), ")".repeat(120));
        parser
            .parse_expr_str(&parens_ok, FileId::new(0))
            .expect("120 nested parens must parse");
        let parens_deep = format!("{}1{}", "(".repeat(512), ")".repeat(512));
        let errs = parser
            .parse_expr_str(&parens_deep, FileId::new(0))
            .expect_err("512 nested parens must hit recursion limit cleanly");
        assert!(
            errs.iter()
                .any(|e| e.to_string().contains("Maximum nesting depth")),
            "{errs:?}"
        );
        let nested_provide = format!(
            "fn p() {{ {} let x = 1; {} }}",
            "provide C = 1 in { ".repeat(64),
            " }".repeat(64)
        );
        parser
            .parse_module_str(&nested_provide, FileId::new(0))
            .expect("64 nested provide scopes must parse on 2 MiB stack");
    });
}

#[test]
fn malformed_nested_blocks_preserve_exact_source_spans() {
    with_ordinary_stack(|| {
        let parser = VerumParser::new();

        // Unclosed outer brace: span must start at byte 7 (the unclosed outer `{`),
        // not corrupt byte offset as a token index.
        let src = "fn f() { { { let x = 1; } }";
        let errs = parser
            .parse_module_str(src, FileId::new(0))
            .expect_err("unclosed outer block must fail");
        let unclosed = errs
            .iter()
            .find(|e| e.to_string().contains("unclosed") || e.to_string().contains("closing '}'"))
            .unwrap_or_else(|| panic!("expected unclosed-block diagnostic, got: {errs:?}"));
        assert_eq!(
            unclosed.span.start, 7,
            "expected span start at unclosed outer '{{' (byte 7), got {:?}",
            unclosed.span
        );
        assert_eq!(
            unclosed.span.end,
            src.len() as u32,
            "expected span end at EOF, got {:?}",
            unclosed.span
        );

        // Unclosed inner brace at depth 40
        let mut deep_unclosed = String::from("fn f() { ");
        for _ in 0..40 {
            deep_unclosed.push('{');
        }
        let inner_open = deep_unclosed.len() as u32 - 1;
        deep_unclosed.push_str(" let x = 1;");
        let errs = parser
            .parse_module_str(&deep_unclosed, FileId::new(0))
            .expect_err("unclosed inner block must fail");
        let unclosed = errs
            .iter()
            .find(|e| e.to_string().contains("unclosed") || e.to_string().contains("closing '}'"))
            .unwrap_or_else(|| panic!("expected unclosed-block diagnostic, got: {errs:?}"));
        assert_eq!(unclosed.span.start, inner_open);

        // Inner statement syntax error at depth 50 preserves span on `=`
        let prefix = format!("fn f() {{ {} let ", "{".repeat(50));
        let eq_offset = prefix.len() as u32;
        let inner_err = format!("{prefix}= 1; {} }}", "}".repeat(50));
        let errs = parser
            .parse_module_str(&inner_err, FileId::new(0))
            .expect_err("inner `let = 1;` must fail");
        assert!(
            errs.iter().any(|e| e.span.start == eq_offset),
            "expected diagnostic at byte {eq_offset}, got: {errs:?}"
        );

        // Malformed nested map recovers without panic and preserves span inside `{ 1: }`
        let bad_map = "fn f() { { 1: }; let ok = 2; }";
        let errs = parser
            .parse_module_str(bad_map, FileId::new(0))
            .expect_err("malformed nested map must fail");
        assert!(
            errs.iter().any(|e| e.span.start >= 9 && e.span.start <= 15),
            "expected span inside malformed map, got: {errs:?}"
        );
    });
}
