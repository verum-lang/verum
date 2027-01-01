//! Exercise the complete match parser, including signed and open range bounds.
use verum_ast::{ExprKind, Literal, LiteralKind, Pattern, PatternKind};
use verum_common::span::FileId;
use verum_fast_parser::{FastParser, ParseResult};

fn first_pattern(source: &str) -> ParseResult<Pattern> {
    let expr = FastParser::new().parse_expr_str(source, FileId::new(0))?;
    let ExprKind::Match { arms, .. } = &expr.kind else {
        panic!("expected match")
    };
    Ok(arms[0].pattern.clone())
}

fn number(literal: &Literal) -> i128 {
    let LiteralKind::Int(integer) = &literal.kind else {
        panic!("expected integer")
    };
    integer.value
}

#[test]
fn signed_pattern_limits_are_exact() {
    for (text, expected) in [
        ("0", 0),
        ("-0", 0),
        ("18446744073709551616", 1_i128 << 64),
        ("170141183460469231731687303715884105727", i128::MAX),
        ("-170141183460469231731687303715884105728", i128::MIN),
        ("-0x8000_0000_0000_0000_0000_0000_0000_0000", i128::MIN),
    ] {
        let source = format!("match 0 {{ {text} => 1, _ => 0 }}");
        let pattern = first_pattern(&source).unwrap();
        let PatternKind::Literal(literal) = &pattern.kind else {
            panic!("expected literal")
        };
        assert_eq!(number(literal), expected, "{source}");
        assert_eq!(
            &source[literal.span.start as usize..literal.span.end as usize],
            text
        );
    }
}

#[test]
fn ranges_retain_the_signed_minimum_at_either_end() {
    for (text, left, right) in [
        (
            format!("{}..={}", i128::MIN, i128::MAX),
            Some(i128::MIN),
            i128::MAX,
        ),
        (format!("..={}", i128::MIN), None, i128::MIN),
    ] {
        let source = format!("match 0 {{ {text} => 1, _ => 0 }}");
        let pattern = first_pattern(&source).unwrap();
        let PatternKind::Range {
            start,
            end,
            inclusive,
        } = &pattern.kind
        else {
            panic!("expected range")
        };
        assert!(*inclusive);
        assert_eq!(start.as_deref().map(number), left);
        assert_eq!(end.as_deref().map(number), Some(right));
    }
}

#[test]
fn an_unrepresentable_bound_reports_the_integer_token_instead_of_matching_zero() {
    for bad in [
        "170141183460469231731687303715884105728",
        "-170141183460469231731687303715884105729",
        "340282366920938463463374607431768211455",
        "-340282366920938463463374607431768211455",
        "340282366920938463463374607431768211456",
        "-340282366920938463463374607431768211456",
        "0xffffffffffffffffffffffffffffffff",
        "0x1_0000_0000_0000_0000_0000_0000_0000_0000",
    ] {
        for (prefix, suffix) in [("", ""), ("", "..=1"), ("..", ""), ("0..=", "")] {
            let source = format!("match 0 {{ {prefix}{bad}{suffix} => 1, _ => 0 }}");
            let errors = first_pattern(&source).unwrap_err();
            let error = &errors[0];
            assert_eq!(error.error_code(), "E003", "{source}");
            assert_eq!(
                &source[error.span.start as usize..error.span.end as usize],
                bad.trim_start_matches('-'),
                "{source}"
            );
        }
    }
}
