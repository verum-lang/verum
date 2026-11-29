//! Immutable arguments use the same place and reference depth as an explicit borrow.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn direct_generic_and_indirect_calls_borrow_the_original_operand_once() {
    let probe = r#"
        type Cell is { first: Int, second: Int };
        static mut CALLS: Int = 0;
        fn next_value() -> Int { unsafe { CALLS += 1; } 17 }
        fn read(value: &Int) -> Int { *value }
        fn checked_read(value: &checked Int) -> Int { *value }
        fn forward<T>(value: &T) -> &T { value }
        fn through(f: fn(&Int) -> Int, cell: &Cell) -> Int { f(cell.second) }
        fn probe() -> Int {
            let cell = Cell { first: 3, second: 11 };
            let held = &cell.second;
            let a = *forward(next_value());
            let b = *forward(held);
            let c = through(read, &cell);
            let d = checked_read(cell.first);
            assert(unsafe { CALLS == 1 });
            let nested = forward<&Int>(held);
            assert(*(*nested) == 11);
            a + b + c + d
        }
    "#;
    let module = source::module_from_units("mod.vr", "mod.vr", probe, &[]);
    source::check_both_images(module, "core.probe", 42);
}

#[test]
fn direct_generic_calls_cannot_invent_exclusive_or_unsafe_access() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    for parameter in ["&mut T", "&checked mut T", "&unsafe T", "&unsafe mut T"] {
        let text = format!(
            "unsafe fn consume<T>(value: {parameter}) {{}} fn probe() {{ unsafe {{ consume(73); }} }}"
        );
        let module = Parser::new(&text).parse_module().unwrap();
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("borrow").with_strict_codegen());
        let error = compiler.compile_module(&module).expect_err(parameter);
        assert!(error.to_string().contains("source argument evidence"), "{parameter}: {error}");
    }
}
