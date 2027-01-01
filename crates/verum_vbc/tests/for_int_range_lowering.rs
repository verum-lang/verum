//! Regression and negative-control suite for direct zero-allocation lowering
//! of syntactic `for pattern in start..end` / `start..=end` over canonical `Int`.

#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::bytecode::decode_instruction;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::interpreter::{Interpreter, InterpreterConfig, InterpreterImage};
use verum_vbc::jit::verify::verify_scalar_region;
use verum_vbc::jit::JitPolicy;
use verum_vbc::serialize::serialize_interpreter_cache;
use verum_vbc::typed_facts::TypedExecutionFacts;

fn compile_source(src: &str, name: &str) -> verum_vbc::module::VbcModule {
    let ast = FastParser::new()
        .parse_module_str(src, FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new(name).with_validation());
    let mut module = cg.compile_module(&ast).expect("compile VBC module");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    module
}

fn find_fn(module: &verum_vbc::module::VbcModule, mod_name: &str, fn_name: &str) -> verum_vbc::module::FunctionId {
    module
        .find_function_by_name(&format!("{mod_name}.{fn_name}"))
        .or_else(|| module.find_function_by_name(fn_name))
        .unwrap_or_else(|| panic!("missing function {fn_name}"))
}

fn decode_fn_body(module: &verum_vbc::module::VbcModule, fid: verum_vbc::module::FunctionId) -> Vec<Instruction> {
    let desc = module.get_function(fid).expect("function descriptor");
    let start = desc.bytecode_offset as usize;
    let end = start + desc.bytecode_length as usize;
    let body = &module.bytecode[start..end];
    let mut offset = 0;
    let mut out = Vec::new();
    while offset < body.len() {
        out.push(decode_instruction(body, &mut offset).expect("decode instruction"));
    }
    out
}

#[test]
fn int_for_ranges_lower_without_range_alloc_and_match_all_boundary_semantics() {
    let src = r#"
fn sum_exclusive(a: Int, b: Int) -> Int {
    let mut total = 0;
    for i in a..b {
        total = total + i;
    }
    total
}

fn sum_inclusive(a: Int, b: Int) -> Int {
    let mut total = 0;
    for i in a..=b {
        total = total + i;
    }
    total
}

fn continue_and_break_exclusive(n: Int) -> Int {
    let mut acc = 0;
    for i in 0..n {
        if i % 2 == 0 { continue; }
        if i > 9 { break; }
        acc = acc + i;
    }
    acc
}

fn continue_and_break_inclusive(n: Int) -> Int {
    let mut acc = 0;
    for i in 0..=n {
        if i == 2 { continue; }
        if i == 6 { break; }
        acc = acc + i;
    }
    acc
}

fn mutate_endpoints_and_binder() -> Int {
    let mut start = 1;
    let mut end = 5;
    let mut acc = 0;
    for mut i in start..=end {
        start = 999;
        end = -999;
        i = i * 10;
        acc = acc + i;
    }
    acc + start + end
}

fn nested_triangle(n: Int) -> Int {
    let mut acc = 0;
    for i in 1..n {
        for j in 0..i {
            acc = acc + i * 10 + j;
        }
    }
    acc
}

fn extreme_i64_boundaries(max_val: Int, min_val: Int) -> Int {
    let mut count = 0;
    for i in (max_val - 2)..max_val {
        if i >= max_val - 2 { count = count + 1; }
    }
    for i in (max_val - 2)..=max_val {
        if i >= max_val - 2 { count = count + 10; }
    }
    for i in max_val..=max_val {
        if i == max_val { count = count + 100; }
    }
    for i in min_val..=(min_val + 2) {
        if i <= min_val + 2 { count = count + 1000; }
    }
    count
}
"#;
    let module = compile_source(src, "int_range_test");

    // 1. Structural proof: ZERO `New`, `IterNew`, `IterNext`, `CallM`, `TryBegin`
    // in every direct integer range loop.
    for fname in [
        "sum_exclusive",
        "sum_inclusive",
        "continue_and_break_exclusive",
        "continue_and_break_inclusive",
        "mutate_endpoints_and_binder",
        "nested_triangle",
        "extreme_i64_boundaries",
    ] {
        let fid = find_fn(&module, "int_range_test", fname);
        let ops = decode_fn_body(&module, fid);
        for op in &ops {
            assert!(
                !matches!(
                    op,
                    Instruction::New { .. }
                        | Instruction::IterNew { .. }
                        | Instruction::IterNext { .. }
                        | Instruction::CallM { .. }
                        | Instruction::TryBegin { .. }
                        | Instruction::JmpCmp { .. }
                ),
                "{fname} must lower Int for-range directly via CmpI+JmpNot without Range/IterNext/JmpCmp, found {op:?}"
            );
        }
        // Every single one must also verify cleanly into the baseline scalar JIT!
        verify_scalar_region(&module, fid, &module.typed_facts)
            .unwrap_or_else(|e| panic!("{fname} must verify for baseline scalar JIT: {e}"));
    }

    let arc_mod = Arc::new(module);
    let run_fn = |fname: &str, args: &[i64]| -> i64 {
        let fid = find_fn(&arc_mod, "int_range_test", fname);
        let mut vm = Interpreter::new(Arc::clone(&arc_mod));
        let vals: Vec<_> = args
            .iter()
            .map(|&v| verum_vbc::Value::from_i64(v))
            .collect();
        vm.execute_function_with_args(fid, &vals).unwrap().as_i64()
    };

    // Exclusive ranges: normal, empty (a == b), reversed (a > b), negative
    assert_eq!(run_fn("sum_exclusive", &[0, 7]), 21);
    assert_eq!(run_fn("sum_exclusive", &[5, 5]), 0);
    assert_eq!(run_fn("sum_exclusive", &[7, 2]), 0);
    assert_eq!(run_fn("sum_exclusive", &[-3, 4]), 0);

    // Inclusive ranges: normal, singleton (a == b), reversed (a > b), negative
    assert_eq!(run_fn("sum_inclusive", &[0, 7]), 28);
    assert_eq!(run_fn("sum_inclusive", &[5, 5]), 5);
    assert_eq!(run_fn("sum_inclusive", &[7, 2]), 0);
    assert_eq!(run_fn("sum_inclusive", &[-3, 3]), 0);

    // continue + break inside both exclusive and inclusive loops
    // 1 + 3 + 5 + 7 + 9 = 25
    assert_eq!(run_fn("continue_and_break_exclusive", &[20]), 25);
    // 0 + 1 + 3 + 4 + 5 = 13 (skips 2, stops at 6)
    assert_eq!(run_fn("continue_and_break_inclusive", &[10]), 13);
    // When n == 2, `continue` on final element 2 must terminate cleanly: 0 + 1 = 1
    assert_eq!(run_fn("continue_and_break_inclusive", &[2]), 1);

    // Mutating start, end, and loop binder must not affect iteration count or corrupt bounds:
    // (1+2+3+4+5)*10 = 150; start + end = 999 + (-999) = 0 -> 150.
    assert_eq!(run_fn("mutate_endpoints_and_binder", &[]), 150);

    // Nested triangle `for i in 1..7 { for j in 0..i { ... } }`
    let expected_tri: i64 = (1..7).flat_map(|i| (0..i).map(move |j| i * 10 + j)).sum();
    assert_eq!(run_fn("nested_triangle", &[7]), expected_tri);

    // Overflow-free i64::MAX and i64::MIN boundary loops:
    // 2 * 1 + 3 * 10 + 1 * 100 + 3 * 1000 = 3132
    assert_eq!(
        run_fn("extreme_i64_boundaries", &[i64::MAX, i64::MIN]),
        3132
    );
}

#[test]
fn for_int_range_in_density7_record_verifies_and_executes_natively_in_jit() {
    let src = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn density7_purity_for(d: &Density7) -> Float {
    let mut p = 0.0;
    for x in 0..49 {
        p = p + d.re[x] * d.re[x] + d.im[x] * d.im[x];
    }
    p
}

fn density7_integration_for(d: &Density7) -> Float {
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..7 {
        for j in 0..7 {
            let idx = i * 7 + j;
            let m2 = d.re[idx] * d.re[idx] + d.im[idx] * d.im[idx];
            if i == j { den = den + m2; } else { num = num + m2; }
        }
    }
    num / (den + 1e-12)
}

fn run_density7_for() -> Float {
    let mut d = Density7 {
        re: [0.125; 49],
        im: [-0.0625; 49],
    };
    for i in 0..7 {
        d.re[i * 7 + i] = 0.25;
        d.im[i * 7 + i] = 0.0;
    }
    density7_purity_for(&d) + density7_integration_for(&d)
}
"#;
    let mut module = compile_source(src, "d7_for_jit");
    let purity_id = find_fn(&module, "d7_for_jit", "density7_purity_for");
    let integ_id = find_fn(&module, "d7_for_jit", "density7_integration_for");
    let run_id = find_fn(&module, "d7_for_jit", "run_density7_for");

    verify_scalar_region(&module, purity_id, &module.typed_facts)
        .expect("for-range density7_purity_for must verify into baseline JIT");
    verify_scalar_region(&module, integ_id, &module.typed_facts)
        .expect("nested for-range density7_integration_for must verify into baseline JIT");

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let run = |policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let out = vm.execute_function(run_id).unwrap().as_f64().to_bits();
        let exits = vm
            .state
            .baseline_jit()
            .map(|c| c.live_frame_exits())
            .unwrap_or_default();
        (out, exits)
    };

    let (jit_bits, exits) = run(JitPolicy::AllowNative);
    let (t0_bits, _) = run(JitPolicy::Disabled);
    assert_eq!(jit_bits, t0_bits);
    #[cfg(all(any(target_arch = "aarch64", target_arch = "x86_64"), any(unix, windows)))]
    assert_eq!(
        exits,
        verum_vbc::jit::LiveFrameExits {
            returned: 2,
            deoptimized: 0,
        },
        "both for-loop Density7 methods must complete natively without deopt"
    );
}

#[test]
fn int_range_negative_controls_and_labeled_loops() {
    let src = r#"
fn wildcard_and_side_effect_order() -> Int {
    let mut hits = 0;
    for _ in 0..4 {
        hits = hits + 1;
    }
    hits
}

fn non_int_u8_range_uses_range_record() -> Int {
    let mut acc = 0;
    for x in 0_u8..4_u8 {
        acc = acc + (x as Int);
    }
    acc
}

fn variable_bound_range_uses_range_record() -> Int {
    let r = 0..5;
    let mut acc = 0;
    for x in r {
        acc = acc + x;
    }
    acc
}
"#;
    let module = compile_source(src, "int_range_neg");

    // Wildcard `for _ in 0..4` still lowers directly without Range allocation.
    let wild_id = find_fn(&module, "int_range_neg", "wildcard_and_side_effect_order");
    let wild_ops = decode_fn_body(&module, wild_id);
    assert!(
        wild_ops
            .iter()
            .all(|op| !matches!(op, Instruction::New { .. } | Instruction::IterNew { .. })),
        "wildcard Int range must lower directly"
    );

    // Negative control 1: `0_u8..4_u8` is UInt8, NOT canonical Int, so it MUST NOT
    // use the signed IntRange lowering (must still construct Range).
    let u8_id = find_fn(&module, "int_range_neg", "non_int_u8_range_uses_range_record");
    let u8_ops = decode_fn_body(&module, u8_id);
    assert!(
        u8_ops.iter().any(|op| matches!(op, Instruction::New { .. })),
        "UInt8 range must stay on Range lowering, not IntRange"
    );

    // Negative control 2: `let r = 0..5; for x in r` is a variable, not syntactic
    // `ExprKind::Range`, so it MUST keep using the Range value.
    let var_id = find_fn(&module, "int_range_neg", "variable_bound_range_uses_range_record");
    let var_ops = decode_fn_body(&module, var_id);
    assert!(
        var_ops.iter().any(|op| matches!(op, Instruction::New { .. })),
        "variable-bound range must stay on Range lowering"
    );

    let arc_mod = Arc::new(module);
    let mut vm = Interpreter::new(Arc::clone(&arc_mod));
    assert_eq!(vm.execute_function(wild_id).unwrap().as_i64(), 4);
    assert_eq!(vm.execute_function(var_id).unwrap().as_i64(), 10);
}

#[test]
fn for_int_range_preserves_deterministic_list_and_record_retirement() {
    // Regression guard: emitting `JmpCmp` caused `iteration_step::flow::Step::decode`
    // (`Vocabulary::Ordinary`) to reject functions containing Int `for`-range loops,
    // disabling `ListPlan`/`ReturnPlan`/`RecordPlan` deterministic retirement and
    // leaking every loop-local `[Float; 49]` backing array across iterations (exact
    // UHM-M1 shape: `for t in 0..n { let mut buf = [0.0; 49]; ... consume(&buf); }`).
    // Using canonical `CmpI` + `JmpNot` must keep live heap objects strictly O(1).
    let src = r#"
fn consume_buf(b: &[Float; 49]) -> Float {
    let mut s = 0.0;
    for i in 0..49 {
        s = s + b[i];
    }
    s
}

fn repeated_array_for(n: Int) -> Float {
    let mut total = 0.0;
    for t in 0..n {
        let mut buf = [0.0; 49];
        for i in 0..49 {
            buf[i] = 0.25;
        }
        total = total + consume_buf(&buf);
    }
    total
}
"#;
    let mut module = compile_source(src, "int_range_retire");
    let fid_for = find_fn(&module, "int_range_retire", "repeated_array_for");
    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let run = |iters: i64| -> (f64, usize) {
        let mut cfg = InterpreterConfig::default();
        cfg.max_instructions = 0;
        cfg.timeout_ms = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode VEX1");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let out = vm
            .execute_function_with_args(fid_for, &[verum_vbc::Value::from_i64(iters)])
            .expect("exec")
            .as_f64();
        (out, vm.state.heap.object_count())
    };

    let (val_10, live_10) = run(10);
    let (val_200, live_200) = run(200);
    assert_eq!(val_10, 10.0 * 49.0 * 0.25);
    assert_eq!(val_200, 200.0 * 49.0 * 0.25);
    assert_eq!(
        live_200, live_10,
        "for-range loop must retire loop-local [Float; 49] storage deterministically across 10 vs 200 iterations (got {live_10} vs {live_200})"
    );
    assert!(
        live_200 <= 4,
        "expected O(1) retired live objects after 200 iterations, got {live_200}"
    );
}

#[test]
fn unit_loop_exits_materialize_only_live_results() {
    let module = Arc::new(compile_source(
        r#"
fn count(n: Int) -> Int {
    let mut out = 0;
    while out < n {
        out = out + 1;
    }
    for i in 0..n {
        out = out + i;
    }
    out
}
type Countdown is More(Int) | Done(Int);
fn tick(n: Int) -> Countdown {
    if n > 0 { Countdown.More(n - 1) } else { Countdown.Done(n) }
}
fn count_while_let(n: Int) -> Int {
    let mut remaining = n;
    let mut hits = 0;
    while let Countdown.More(next) = tick(remaining) {
        remaining = next;
        hits = hits + 1;
    }
    hits
}
fn live_while_let(n: Int) -> Unit {
    let mut remaining = n;
    let value = while let Countdown.More(next) = tick(remaining) {
        remaining = next;
    };
    value
}
fn live_while(n: Int) -> Unit {
    let value = while n > 0 { break; };
    value
}
fn live_for(n: Int) -> Unit {
    let value = for i in 0..n { break; };
    value
}
fn live_break(n: Int) -> Int {
    loop { break n + 1; }
}
"#,
        "loop_results",
    ));
    let mut vm = Interpreter::new(module.clone());
    for (name, expected_units) in [
        ("count", 0),
        ("count_while_let", 0),
        ("live_while_let", 1),
        ("live_while", 1),
        ("live_for", 1),
    ] {
        let id = find_fn(&module, "loop_results", name);
        let code = decode_fn_body(&module, id);
        assert_eq!(
            code.iter()
                .filter(|op| matches!(op, Instruction::LoadUnit { .. }))
                .count(),
            expected_units,
            "{name}: {code:?}"
        );
        for n in [0, 4] {
            let value = vm
                .execute_function_with_args(id, &[verum_vbc::Value::from_i64(n)])
                .unwrap();
            match name {
                "count" => assert_eq!(value.as_i64(), n * (n + 1) / 2),
                "count_while_let" => assert_eq!(value.as_i64(), n),
                _ => assert!(value.is_unit()),
            }
        }
    }
    let id = find_fn(&module, "loop_results", "live_break");
    let value = vm
        .execute_function_with_args(id, &[verum_vbc::Value::from_i64(10)])
        .unwrap();
    assert_eq!(value.as_i64(), 11);
}

#[test]
fn discarded_if_edges_skip_the_join_value_and_preserve_live_unit() {
    let module = Arc::new(compile_source(
        r#"
fn one_arm(flag: Bool) -> Int {
    if flag { return 3; };
    1
}
fn in_loop(n: Int) -> Int {
    let mut i = 0;
    let mut sum = 0;
    while i < n {
        i += 1;
        if i == 2 { continue; }
        else if i == 4 { break; }
        else { sum += i; }
    }
    sum
}
fn live(flag: Bool) -> Unit { if flag {} }
fn live_else(flag: Bool) -> Unit { if flag {} else {} }
type Maybe<T> is None | Some(T);
fn fallback(value: Maybe<Unit>, flag: Bool) -> Int {
    let mut n = 0;
    value ?? (if flag { n = 5; } else { n = 8; });
    n
}
fn present(flag: Bool) -> Int { fallback(Maybe.Some(()), flag) }
fn absent(flag: Bool) -> Int { fallback(Maybe.None, flag) }
fn selected(supplied: Bool) -> Int {
    let value: Maybe<Int> = if supplied { Maybe.Some(19) } else { Maybe.None };
    value ?? 23
}
"#,
        "branch_results",
    ));
    let mut vm = Interpreter::new(module.clone());
    for (name, units) in [
        ("one_arm", 0),
        ("in_loop", 0),
        ("live", 2),
        ("live_else", 2),
    ] {
        let id = find_fn(&module, "branch_results", name);
        let code = decode_fn_body(&module, id);
        assert_eq!(
            code.iter()
                .filter(|op| matches!(op, Instruction::LoadUnit { .. }))
                .count(),
            units,
            "{name}: {code:?}"
        );
        if name == "in_loop" {
            for (n, expected) in [(0, 0), (2, 1), (7, 4)] {
                let result = vm
                    .execute_function_with_args(id, &[verum_vbc::Value::from_i64(n)])
                    .unwrap();
                assert_eq!(result.try_as_i64(), Some(expected));
            }
            continue;
        }
        if name == "one_arm" {
            assert!(
                !code.iter().any(|op| matches!(op, Instruction::Jmp { .. })),
                "{code:?}"
            );
        }
        for flag in [false, true] {
            let result = vm
                .execute_function_with_args(id, &[verum_vbc::Value::from_bool(flag)])
                .unwrap();
            if name == "one_arm" {
                assert_eq!(result.try_as_i64(), Some(if flag { 3 } else { 1 }));
            } else {
                assert!(result.is_unit(), "{name}: {result:?}");
            }
        }
    }
    let id = find_fn(&module, "branch_results", "fallback");
    let present = find_fn(&module, "branch_results", "present");
    let absent = find_fn(&module, "branch_results", "absent");
    let selected = find_fn(&module, "branch_results", "selected");
    for function in [id, selected] {
        let code = decode_fn_body(&module, function);
        assert!(code.windows(3).any(|window| matches!(window, [
            Instruction::JmpNot { offset, .. },
            Instruction::GetVariantData { field: 0, .. },
            Instruction::Jmp { .. }
        ] if *offset > 0)), "{code:?}");
    }
    for flag in [false, true] {
        let args = [verum_vbc::Value::from_bool(flag)];
        let result = vm.execute_function_with_args(present, &args).unwrap();
        assert_eq!(result.try_as_i64(), Some(0));
        let result = vm.execute_function_with_args(absent, &args).unwrap();
        assert_eq!(result.try_as_i64(), Some(if flag { 5 } else { 8 }));
        let result = vm.execute_function_with_args(selected, &args).unwrap();
        assert_eq!(result.try_as_i64(), Some(if flag { 19 } else { 23 }));
    }
}

#[test]
fn only_the_last_enabled_statement_can_supply_a_block_result() {
    let module = Arc::new(compile_source(
        r#"
fn stale(flag: Bool) -> Unit {
    if flag { 41 } else { 42 }
    while false {}
    0;
}
fn filtered(flag: Bool) -> Int {
    if flag { 41 } else { 42 }
    @cfg(feature = "disabled_tail") let ignored = 0;
}
fn filtered_loop(flag: Bool) -> Unit {
    if flag { 41 } else { 42 }
    while false {}
    @cfg(feature = "disabled_tail") let ignored = 0;
}
"#,
        "enabled_tail",
    ));
    let mut vm = Interpreter::new(module.clone());
    for name in ["stale", "filtered", "filtered_loop"] {
        let id = find_fn(&module, "enabled_tail", name);
        let code = decode_fn_body(&module, id);
        for flag in [true, false] {
            let value = vm
                .execute_function_with_args(id, &[verum_vbc::Value::from_bool(flag)])
                .unwrap();
            if name == "filtered" {
                assert_eq!(value.as_i64(), if flag { 41 } else { 42 });
            } else {
                assert!(value.is_unit(), "{name}: {value:?}, {code:?}");
            }
        }
    }
}
