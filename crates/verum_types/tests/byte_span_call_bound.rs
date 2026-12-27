//! A byte transfer has no result to retire. The enclosing function can
//! independently return its destination, including in a synchronous callback.
#[path = "support/callable_diagnostics.rs"]
mod callable_diagnostics;

use callable_diagnostics::{assert_open_callback_rejected, errors};
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{Type, TypeChecker, TypeError};

const OPERATIONS: [&str; 3] = ["memcpy", "memmove", "memset"];

#[test]
fn transfers_synthesize_unit_without_a_result_context() {
    for op in OPERATIONS {
        for source in [
            format!(r#"@intrinsic("{op}", 1, 2, 3)"#),
            format!("@vbc({op}, 1, 2, 3)"),
        ] {
            let expression = Parser::new(&source).parse_expr().unwrap();
            let mut checker = TypeChecker::new();
            checker.register_builtins();
            assert_eq!(
                checker.synth_expr(&expression).unwrap().ty,
                Type::Unit,
                "{source}"
            );
        }
    }
}

#[test]
fn discarding_the_transfer_keeps_the_address_wrapper_synchronous() {
    for op in OPERATIONS {
        let source = format!(
            r#"@intrinsic("{op}")
            fn transfer(dst: Int, arg: Int, n: Int) -> Int {{
                if n <= 0 {{ return dst; }}
                @intrinsic("{op}", dst, arg, n);
                dst
            }}
            fn accept(callback: fn(Int) -> Int) {{}}
            fn install() {{ accept(|n: Int| transfer(1, 2, n)); }}"#
        );
        let found = errors(&source);
        assert!(found.is_empty(), "{source}: {found:?}");
    }
}

#[test]
fn a_synchronous_transfer_does_not_cover_other_operations_in_the_wrapper() {
    for op in OPERATIONS {
        let source = format!(
            r#"@intrinsic("{op}")
            fn transfer(dst: Int, arg: Int, n: Int) -> Int {{
                @intrinsic("{op}", dst, arg, n);
                let status: Int = @intrinsic("GPU_SET_DEVICE", n);
                dst
            }}
            static mut CALLBACK: fn(Int, Int, Int) -> Int = transfer;"#
        );
        assert_open_callback_rejected(&source, "transfer", List::from_elem(Type::Int, 3));
    }
}

#[test]
fn transfer_requires_three_operands_after_the_selector() {
    for op in OPERATIONS {
        for (operands, count) in [("1, 2", 2), ("1, 2, 3, 4", 4)] {
            let source = format!(r#"@intrinsic("{op}", {operands})"#);
            let expression = Parser::new(&source).parse_expr().unwrap();
            let mut checker = TypeChecker::new();
            checker.register_builtins();
            let result = checker.synth_expr(&expression);
            assert!(
                matches!(result, Err(TypeError::WrongArgCount {
                    ref method, expected: 3, actual, ..
                }) if method.as_str() == op && actual == count),
                "{source}: {result:?}"
            );
        }
    }
}

#[test]
fn transfer_itself_cannot_supply_an_integer_result() {
    for op in OPERATIONS {
        let source = format!(r#"fn bad() -> Int {{ @intrinsic("{op}", 1, 2, 3) }}"#);
        let found = errors(&source);
        assert!(
            found.iter().any(|error| error.contains("Mismatch")),
            "{source}: {found:?}"
        );
    }
}
