//! T1539: a block hands its tail value to the caller before local cleanup.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::Interpreter,
};

const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
type Count is { value: Int };
type Watch is { counter: &mut Count, digit: Int };
implement Drop for Watch {
    fn drop(&mut self) { self.counter.value = self.counter.value * 10 + self.digit; }
}
"#;

fn run(source: &str) -> i64 {
    run_inspecting(source, |_| {})
}

fn run_inspecting(source: &str, inspect: impl FnOnce(&verum_vbc::VbcModule)) -> i64 {
    let ast = Parser::new(&format!("{DECLARATIONS}\n{source}"))
        .parse_module()
        .expect("parse");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("block_lifetime"));
    canonical_drop::initialize(&mut codegen);
    let module = codegen.compile_additional_module(&ast).expect("compile");
    inspect(&module);
    let probe = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".probe"))
        })
        .expect("probe")
        .id;
    Interpreter::new(Arc::new(module))
        .execute_function(probe)
        .expect("execute")
        .as_i64()
}

#[test]
fn outer_owner_copy_and_direct_handoff_agree_across_cfg_filtering() {
    use verum_vbc::{Instruction, bytecode::decode_instructions};

    // Only make owns the original locals. Mutating the received digit
    // distinguishes the caller's drop from each source's lexical drop.
    let observe = |body: &str, flag: bool| {
        let source = format!(
            r#"
fn make(counter: &mut Count, flag: Bool) -> Watch {{
    {body}
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    let mut before = 0;
    {{
        let mut received = make(&mut counter, {flag});
        before = counter.value;
        received.digit = received.digit + 5;
    }}
    before * 1000 + counter.value
}}
"#
        );
        let mut copied = false;
        let trace = run_inspecting(&source, |module| {
            let make = module
                .functions
                .iter()
                .find(|f| {
                    module
                        .get_string(f.name)
                        .is_some_and(|name| name.ends_with(".make"))
                })
                .expect("make");
            let start = make.bytecode_offset as usize;
            let code =
                decode_instructions(&module.bytecode[start..start + make.bytecode_length as usize])
                    .expect("make bytecode");
            copied = code.iter().any(|op| {
                matches!(op, Instruction::CloneTyped { type_ref, .. } if type_ref == &make.return_type)
            });
        });
        (trace / 1000, trace % 1000, copied)
    };

    const FIRST: &str = "let a = Watch { counter, digit: 1 };";
    const SECOND: &str = "let b = Watch { counter, digit: 2 };";
    const FILTERED: &str = r#"@cfg(feature = "disabled_tail") return Watch { counter, digit: 9 };"#;

    for flag in [true, false] {
        let direct = observe(&format!("{FIRST} a"), flag);
        assert_eq!(direct, (0, 6, false));
        assert_eq!(observe(&format!("{FIRST} @cfg(all()) a"), flag), direct);

        for (locals, other, expected) in [
            ("", "a", (1, 16, true)),
            (SECOND, "b", (21, if flag { 216 } else { 217 }, true)),
        ] {
            let body = format!("{FIRST} {locals} if flag {{ a }} else {{ {other} }}");
            let plain = observe(&body, flag);
            let filtered = observe(&format!("{body}\n{FILTERED}"), flag);
            assert_eq!(filtered, plain, "filtered tail, flag={flag}, {body}");
            assert_eq!(plain, expected, "branch copy, flag={flag}, {body}");
        }
    }
}

#[test]
fn returning_a_local_transfers_its_drop_obligation_to_the_caller() {
    assert_eq!(
        run(r#"
fn make(counter: &mut Count) -> Watch {
    let value = Watch { counter, digit: 1 };
    value
}

fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let value = make(&mut counter); if counter.value != 0 { return 99; } }
    counter.value
}
"#),
        1
    );
}

#[test]
fn active_statement_transfers_its_local_owner() {
    assert_eq!(
        run(r#"
fn make(counter: &mut Count) -> Watch {
    let value = Watch { counter, digit: 1 };
    @cfg(all()) value
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let value = make(&mut counter); if counter.value != 0 { return 99; } }
    counter.value
}
"#),
        1
    );
}

#[test]
fn filtered_statement_does_not_hide_the_active_owner_transfer() {
    assert_eq!(
        run(r#"
fn make(counter: &mut Count, flag: Bool) -> Watch {
    if flag { let value = Watch { counter, digit: 1 }; value }
    else { let value = Watch { counter, digit: 2 }; value }
    @cfg(feature = "disabled_tail") return Watch { counter, digit: 9 };
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let value = make(&mut counter, true); if counter.value != 0 { return 99; } }
    { let value = make(&mut counter, false); if counter.value != 1 { return 98; } }
    counter.value
}
"#),
        12
    );
}

#[test]
fn nested_block_tails_remain_live_until_the_receiving_scope_ends() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let value = { let inner = Watch { counter: &mut counter, digit: 2 }; inner };
        if counter.value != 0 { return 99; }
    }
    counter.value
}
"#),
        2
    );
}

#[test]
fn returning_one_local_preserves_reverse_drop_order_for_other_locals() {
    assert_eq!(
        run(r#"
fn make(counter: &mut Count) -> Watch {
    let first = Watch { counter, digit: 1 };
    let returned = Watch { counter, digit: 3 };
    let last = Watch { counter, digit: 2 };
    returned
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let value = make(&mut counter); if counter.value != 21 { return 99; } }
    counter.value
}
"#),
        213
    );
}

#[test]
fn explicit_drop_of_a_returned_local_runs_once() {
    assert_eq!(
        run(r#"
fn make(counter: &mut Count) -> Watch {
    let value = Watch { counter, digit: 4 };
    value
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let value = make(&mut counter); drop(value); }
    counter.value
}
"#),
        4
    );
}

#[test]
fn discarded_forwarding_expressions_keep_scope_cleanup() {
    for expression in [
        "{ let value = Watch { counter: &mut counter, digit: 1 }; value }",
        "({ let value = Watch { counter: &mut counter, digit: 1 }; value })",
        "unsafe { let value = Watch { counter: &mut counter, digit: 1 }; value }",
        "{ { let value = Watch { counter: &mut counter, digit: 1 }; value } }",
        "if true { let value = Watch { counter: &mut counter, digit: 1 }; value } else { let value = Watch { counter: &mut counter, digit: 2 }; value }",
        "if false { let value = Watch { counter: &mut counter, digit: 2 }; value } else { let value = Watch { counter: &mut counter, digit: 1 }; value }",
        "match true { true => { let value = Watch { counter: &mut counter, digit: 1 }; value }, false => { let value = Watch { counter: &mut counter, digit: 2 }; value } }",
    ] {
        let source = format!(
            "fn probe() -> Int {{ let mut counter = Count {{ value: 0 }}; {expression}; counter.value }}"
        );
        assert_eq!(run(&source), 1, "discarded {expression}");
    }
}

#[test]
fn discarded_if_keeps_the_other_exit_and_does_not_own_borrowed_results() {
    assert_eq!(
        run(r#"
fn one(owner: Watch, flag: Bool) {
    if flag { return; };
}
fn two(owner: Watch, flag: Bool) {
    if flag {} else { return; };
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    one(Watch { counter: &mut counter, digit: 1 }, false);
    one(Watch { counter: &mut counter, digit: 2 }, true);
    two(Watch { counter: &mut counter, digit: 3 }, true);
    two(Watch { counter: &mut counter, digit: 4 }, false);
    {
        let kept = Watch { counter: &mut counter, digit: 5 };
        if counter.value == 1234 { &kept } else { &kept };
        if counter.value != 1234 { return -1; }
    }
    counter.value
}
"#),
        12345
    );
}

#[test]
fn loop_body_tails_are_discarded_on_each_iteration() {
    for loop_expr in [
        "while i < 2 { i += 1; let value = Watch { counter: &mut counter, digit: 1 }; value }",
        "for n in 0..2 { let value = Watch { counter: &mut counter, digit: 1 }; value }",
        "loop { if i == 2 { break; }; i += 1; let value = Watch { counter: &mut counter, digit: 1 }; value }",
    ] {
        let source = format!(
            "fn probe() -> Int {{ let mut counter = Count {{ value: 0 }}; let mut i = 0; {loop_expr}; counter.value }}"
        );
        assert_eq!(run(&source), 11, "discarded {loop_expr}");
    }
}

#[test]
fn discarded_borrowed_tail_does_not_drop_its_referent() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let value = Watch { counter: &mut counter, digit: 1 };
        { let borrowed = &value; borrowed };
        if counter.value != 0 { return 99; }
    }
    counter.value
}
"#),
        1
    );
}

#[test]
fn discarded_raw_tail_does_not_drop_its_referent() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let value = Watch { counter: &mut counter, digit: 1 };
        unsafe { let raw = &value as *const Watch; raw };
        if counter.value != 0 { return 99; }
    }
    counter.value
}
"#),
        1
    );
}

#[test]
fn used_forwarding_results_keep_the_selected_local_alive() {
    for expression in [
        "({ let value = Watch { counter, digit: 1 }; value })",
        "unsafe { let value = Watch { counter, digit: 1 }; value }",
        "if true { let value = Watch { counter, digit: 1 }; value } else { let value = Watch { counter, digit: 2 }; value }",
        "if false { let value = Watch { counter, digit: 2 }; value } else { let value = Watch { counter, digit: 1 }; value }",
        "match true { true => { let value = Watch { counter, digit: 1 }; value }, false => { let value = Watch { counter, digit: 2 }; value } }",
    ] {
        let source = format!(
            r#"
fn make(counter: &mut Count) -> Watch {{ {expression} }}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{ let value = make(&mut counter); if counter.value != 0 {{ return 99; }} }}
    counter.value
}}
"#
        );
        assert_eq!(run(&source), 1, "used {expression}");
    }
}

#[test]
fn discarded_break_evaluates_unit_operand_before_retiring_locals() {
    for (operand, iterations) in [
        ("while i < 2 { i += 1; }", 2),
        ("while i is 0 { i += 1; }", 1),
        ("for n in 0..2 { i += 1; }", 2),
        ("(i += 1)", 1),
    ] {
        let source = format!(
            r#"
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    let mut i = 0;
    loop {{
        if i != 0 {{ return -1; }}
        let value = Watch {{ counter: &mut counter, digit: 7 }};
        break {operand};
    }};
    i * 100 + counter.value
}}
"#
        );
        assert_eq!(run(&source), iterations * 100 + 7, "{operand}");
    }
}

#[test]
fn discarded_loop_break_value_keeps_its_local_cleanup() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    loop { break { let value = Watch { counter: &mut counter, digit: 1 }; value }; };
    counter.value
}
"#),
        1
    );
}

#[test]
fn used_loop_break_value_transfers_its_local_tail() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let value = loop { break { let inner = Watch { counter: &mut counter, digit: 1 }; inner }; };
        if counter.value != 0 { return 99; }
    }
    counter.value
}
"#),
        1
    );
}

#[test]
fn deferred_block_tail_is_discarded() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { defer { let value = Watch { counter: &mut counter, digit: 1 }; value }; }
    counter.value
}
"#),
        1
    );
}

#[test]
fn finally_discards_its_tail_while_the_try_result_stays_live() {
    assert_eq!(
        run(r#"
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let value = try { let value = Watch { counter: &mut counter, digit: 1 }; value }
            finally { let cleanup = Watch { counter: &mut counter, digit: 2 }; cleanup };
        if counter.value != 2 { return 99; }
    }
    counter.value
}
"#),
        21
    );
}

#[test]
fn discarded_try_and_recover_tails_keep_cleanup() {
    for expr in [
        "try { let value = Watch { counter: &mut counter, digit: 1 }; value } recover { _ => { let value = Watch { counter: &mut counter, digit: 2 }; value } }",
        "try { throw 7; } recover { _ => { let value = Watch { counter: &mut counter, digit: 1 }; value } }",
    ] {
        let source = format!(
            "fn probe() -> Int {{ let mut counter = Count {{ value: 0 }}; {expr}; counter.value }}"
        );
        assert_eq!(run(&source), 1, "{expr}");
    }
}

#[test]
fn discarded_parent_still_consumes_condition_and_call_argument_values() {
    assert_eq!(
        run(r#"
fn inspect(counter: &Count) -> Bool { counter.value == 0 }
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    if inspect({ let alias = &counter; alias }) {
        let value = Watch { counter: &mut counter, digit: 1 }; value
    } else { let value = Watch { counter: &mut counter, digit: 2 }; value };
    counter.value
}
"#),
        1
    );
}

#[test]
fn a_nested_match_binder_does_not_replace_another_arms_result_type() {
    assert_eq!(run(r#"
public type Reply<T,E> is Present(T) | Failed(E);
public type Statement is First(Int) | Second(Int);
public type Prepared is Ready(Int);
fn parse_value() -> Reply<Statement, Int> { Reply.Present(Second(11)) }
fn prepare() -> Reply<Prepared, Int> { Reply.Present(Ready(41)) }
fn probe() -> Int {
    let stmt_ast = match parse_value() {
        Reply.Present(s) => s,
        Reply.Failed(e) => {
            let prepared = match prepare() {
                Reply.Present(s) => s,
                Reply.Failed(err) => { return err; }
            };
            return e;
        }
    };
    match stmt_ast {
        First(v) => v,
        Second(v) => v,
    }
}
"#), 11);
}

#[test]
fn forwarding_a_temporary_sum_field_keeps_its_sibling_cleanup() {
    let value = run(r#"
type Packet is Empty | Pair(Watch, Watch);
fn make(first: &mut Count, second: &mut Count) -> Packet {
    Packet.Pair(Watch { counter: first, digit: 1 }, Watch { counter: second, digit: 2 })
}
fn select_first(first: &mut Count, second: &mut Count) -> Watch {
    match make(first, second) {
        Packet.Pair(_, other) if false => other,
        Packet.Pair(chosen, _) => chosen,
        _ => panic("expected a pair"),
    }
}
fn probe() -> Int {
    let mut first = Count { value: 0 };
    let mut second = Count { value: 0 };
    {
        let selected = select_first(&mut first, &mut second);
        if first.value != 0 || second.value != 2 { return 0; }
    }
    first.value * 10 + second.value
}
"#);
    assert_eq!(value, 12);
}
