//! T0657 — call-site precondition obligations, end to end through
//! the wp engine and the Z3 discharge.
//!
//! Root class: `verum verify` generated ZERO obligations from
//! function bodies. Three cooperating gaps: (1) the live pipeline
//! never asked the wp engine for body obligations; (2) the wp
//! engine's call-site arm only fired with a populated symbol table
//! that no production caller populated; (3) `extract_contract` read
//! only the legacy `@requires` ATTRIBUTE spelling, never the modern
//! `FunctionDecl.requires`/`.ensures` FIELDS. A call violating a
//! callee precondition therefore reported `Proved`.
//!
//! These pins hold the fix at its semantic core: parse REAL Verum
//! syntax, build the module contract table, generate body-obligation
//! VCs, discharge through `HoareZ3Verifier`, and assert both
//! verdict directions plus blame metadata.
//!
//! NOTE: `crates/*/tests/` does not gate in CI until T0709 lands
//! (`cargo test --workspace --lib --bins` skips integration tests);
//! placed here per repository layout policy regardless.

use verum_ast::span::FileId;
use verum_fast_parser::FastParser;
use verum_smt::context::Context as SmtContext;
use verum_verification::vcgen::{Formula, VCGenerator, VCKind};
use verum_verification::{HoareZ3Verifier, LabeledVerificationResult};

/// Parse a module, generate the named function's body-obligation
/// VCs with the module's contract table, and discharge every
/// non-trivial one. Returns the first invalid outcome (with the
/// generator for blame lookups), or None when everything holds.
fn discharge_body_obligations(
    source: &str,
    func_name: &str,
) -> (VCGenerator, Option<LabeledVerificationResult>) {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(0))
        .expect("test source must parse");

    let table = VCGenerator::build_module_contract_table(&module);
    let mut vcgen = VCGenerator::new().with_symbol_table(table);

    let func = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            verum_ast::ItemKind::Function(fd) if fd.name.as_str() == func_name => Some(fd.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("function '{func_name}' not found in test source"));

    let vcs = vcgen.generate_body_obligation_vcs(&func);

    let ctx = SmtContext::new();
    let verifier = HoareZ3Verifier::new(&ctx).with_timeout(30_000);

    for vc in vcs.iter() {
        let formula = vc.formula.simplify();
        if formula == Formula::True {
            continue;
        }
        let outcome = verifier
            .verify_labeled_formula(&formula)
            .expect("solver must give a verdict on these small formulas");
        if !outcome.valid {
            return (vcgen, Some(outcome));
        }
    }
    (vcgen, None)
}

const DIVIDE: &str = r#"
fn divide(a: Int, b: Int) -> Int requires b != 0 { a / b }
"#;

/// The T0657 repro: a literal 0 argument unconditionally violating
/// `requires b != 0` must FAIL, and the blame must name the
/// call-site precondition.
#[test]
fn literal_zero_argument_fails_with_precondition_blame() {
    let source = format!(
        "{DIVIDE}
fn caller_with_literal_zero() -> Int {{ divide(10, 0) }}
"
    );
    let (vcgen, invalid) = discharge_body_obligations(&source, "caller_with_literal_zero");
    let outcome = invalid.expect("divide(10, 0) against 'requires b != 0' must NOT verify");

    let blamed_kinds: Vec<VCKind> = outcome
        .failed_labels
        .iter()
        .filter_map(|id| vcgen.obligation_meta(*id).map(|m| m.kind))
        .collect();
    assert!(
        blamed_kinds.contains(&VCKind::Precondition),
        "the counterexample model must blame the call-site precondition, got {blamed_kinds:?}"
    );
    let messages: Vec<String> = outcome
        .failed_labels
        .iter()
        .filter_map(|id| vcgen.obligation_meta(*id).map(|m| m.message.to_string()))
        .collect();
    assert!(
        messages.iter().any(|m| m.contains("divide") && m.contains("b != 0")),
        "blame message must name the callee and its requires clause, got {messages:?}"
    );
}

/// A guard establishing the precondition must verify — woven
/// obligations carry their branch context (the pre-fix side-channel
/// pushed the obligation with NO guard in scope).
#[test]
fn guarded_call_verifies() {
    let source = format!(
        "{DIVIDE}
fn guarded(a: Int, b: Int) -> Int {{ if b != 0 {{ divide(a, b) }} else {{ 0 }} }}
"
    );
    let (_, invalid) = discharge_body_obligations(&source, "guarded");
    assert!(
        invalid.is_none(),
        "a call guarded by its exact precondition must verify: {invalid:?}"
    );
}

#[test]
fn loop_havoc_keeps_explicit_and_inferred_boolean_sorts() {
    for binding in ["quoted: Bool", "quoted"] {
        let source = format!(
            r#"{DIVIDE}
            fn scan() {{
                let mut {binding} = false;
                for i in 0..2 {{
                    if quoted && i > 0 {{
                        let n = divide(10, i);
                    }}
                    quoted = true;
                }}
            }}
            "#
        );
        let (_, invalid) = discharge_body_obligations(&source, "scan");
        assert!(invalid.is_none(), "{binding}: {invalid:?}");

        // At i = 1 the previous iteration set quoted. Substituting
        // the initial false, or dropping the branch, would accept this.
        let changed = source.replace("divide(10, i)", "divide(10, i - 1)");
        let (_, invalid) = discharge_body_obligations(&changed, "scan");
        assert!(invalid.is_some(), "missed second-iteration fault in {binding}");
    }
}

#[test]
fn fresh_iteration_names_cannot_capture_source_parameters() {
    for param in ["i__it0", "other"] {
        for body in [
            "let mut i = 0; while i < 2 { CALL i += 1; }",
            "for i in 0..2 { CALL }",
        ] {
            // The parameter cannot equal both 0 and 1. Capturing it under
            // the induction variable would turn the guard into i != i.
            let call = format!("if i != {param} {{ let n = divide(10, 0); }}");
            let body = body.replace("CALL", &call);
            let source = format!("{DIVIDE} fn run({param}: Int) {{ {body} }}");
            let (_, invalid) = discharge_body_obligations(&source, "run");
            assert!(invalid.is_some(), "captured input in {source}");

            let safe = source.replace("divide(10, 0)", &format!("divide(10, i - {param})"));
            let (_, invalid) = discharge_body_obligations(&safe, "run");
            assert!(invalid.is_none(), "guarded difference in {safe}: {invalid:?}");
        }
    }
}

#[test]
fn loop_havoc_keeps_integer_state_numeric() {
    let source = format!(
        r#"{DIVIDE}
        fn count() {{
            let mut i = 0;
            while i < 2 {{
                if i > 0 {{
                    let n = divide(10, i);
                }}
                i += 1;
            }}
        }}
        "#
    );
    let (_, invalid) = discharge_body_obligations(&source, "count");
    assert!(invalid.is_none(), "{invalid:?}");
    let changed = source.replace("divide(10, i)", "divide(10, i - 1)");
    let (_, invalid) = discharge_body_obligations(&changed, "count");
    assert!(invalid.is_some());
}

/// `let`-bound arguments flow through wp substitution: a binding
/// that satisfies the precondition verifies…
#[test]
fn let_bound_satisfying_argument_verifies() {
    let source = format!(
        "{DIVIDE}
fn let_ok(a: Int) -> Int {{ let d = 5; divide(a, d) }}
"
    );
    let (_, invalid) = discharge_body_obligations(&source, "let_ok");
    assert!(
        invalid.is_none(),
        "let d = 5; divide(a, d) must verify — wp folds the tail before the lets: {invalid:?}"
    );
}

/// …and a binding that violates it fails.
#[test]
fn let_bound_violating_argument_fails() {
    let source = format!(
        "{DIVIDE}
fn let_bad(a: Int) -> Int {{ let d = 0; divide(a, d) }}
"
    );
    let (_, invalid) = discharge_body_obligations(&source, "let_bad");
    assert!(
        invalid.is_some(),
        "let d = 0; divide(a, d) must fail the call-site precondition"
    );
}

/// The caller's own `requires` is a hypothesis for its body's
/// obligations (Hoare-triple closure).
#[test]
fn caller_requires_flows_into_obligation() {
    let source = format!(
        "{DIVIDE}
fn pre_flows(a: Int, b: Int) -> Int requires b > 3 {{ divide(a, b) }}
"
    );
    let (_, invalid) = discharge_body_obligations(&source, "pre_flows");
    assert!(
        invalid.is_none(),
        "requires b > 3 implies b != 0 — the obligation must discharge under it: {invalid:?}"
    );
}

/// A caller `requires` too weak to imply the callee's must fail.
#[test]
fn weak_caller_requires_fails() {
    let source = format!(
        "{DIVIDE}
fn pre_weak(a: Int, b: Int) -> Int requires b >= 0 {{ divide(a, b) }}
"
    );
    let (_, invalid) = discharge_body_obligations(&source, "pre_weak");
    assert!(
        invalid.is_some(),
        "b >= 0 admits b == 0 — the call-site precondition must fail"
    );
}

/// Modern clause syntax lands in the contract table:
/// `extract_contract` must read the `requires`/`ensures` FIELDS
/// (the legacy path read only `@requires` attributes — T0657 gap 3).
#[test]
fn modern_clause_syntax_reaches_the_contract_table() {
    let module = FastParser::new()
        .parse_module_str(DIVIDE, FileId::new(0))
        .expect("parse");
    let table = VCGenerator::build_module_contract_table(&module);
    let sig = match table.get_function("divide") {
        verum_common::Maybe::Some(s) => s,
        verum_common::Maybe::None => panic!("divide must be registered in the contract table"),
    };
    assert!(
        sig.precondition != Formula::True,
        "field-declared `requires b != 0` must produce a non-trivial precondition formula"
    );
}

/// Two distinct unmodeled expressions must translate to DISTINCT
/// uninterpreted terms. A shared `unknown()` constant let Z3 prove
/// unrelated expressions equal — a false-`Proved` channel.
#[test]
fn distinct_unknown_expressions_do_not_compare_equal() {
    // `requires` on Text parameters produces formulas over
    // expressions the translator does not model numerically; the
    // obligation `t == u` between two DIFFERENT unknowns must NOT
    // discharge.
    let source = r#"
fn takes(t: Text, u: Text) -> Int requires t == u { 1 }
fn caller(x: Text, y: Text) -> Int { takes(x, y) }
"#;
    // x and y are distinct free variables — `x == y` must not be
    // provable; the point is it must ALSO not be provable when the
    // arguments are expression forms the translator renders as
    // fresh unknowns.
    let (_, invalid) = discharge_body_obligations(source, "caller");
    assert!(
        invalid.is_some(),
        "t == u with unconstrained distinct arguments must not verify"
    );
}

#[test]
fn simultaneous_preconditions_do_not_rewrite_an_actual_argument() {
    let source = r#"
fn same(x: Int, y: Int) -> Int requires x == y { x }
fn wrong(y: Int) -> Int requires y != 0 { same(y, 0) }
fn correct(y: Int) -> Int requires y == 0 { same(y, 0) }
fn swap(x: Int, y: Int) -> Int requires x != y { same(y, x) }
fn disjoint(t: Int) -> Int requires t != 0 { same(t, 0) }
"#;
    for caller in ["wrong", "swap", "disjoint"] {
        let (_, invalid) = discharge_body_obligations(source, caller);
        assert!(invalid.is_some(), "{caller}: caller input was captured");
    }
    assert!(discharge_body_obligations(source, "correct").1.is_none());
}

#[test]
fn anonymous_parameters_still_consume_positional_arguments() {
    let source = r#"
fn second(_: Int, y: Int) -> Int requires y == 1 { y }
fn wrong() -> Int { second(1, 0) }
fn correct() -> Int { second(0, 1) }
"#;
    assert!(discharge_body_obligations(source, "wrong").1.is_some());
    assert!(discharge_body_obligations(source, "correct").1.is_none());
}

fn discharge_body_obligations_with_verified(
    source: &str,
    func_name: &str,
    verified_callees: &[&str],
) -> (VCGenerator, Option<LabeledVerificationResult>) {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(0))
        .expect("test source must parse");

    let mut table = VCGenerator::build_module_contract_table(&module);
    for callee in verified_callees {
        table.mark_clause_postcondition_verified(callee);
    }
    let mut vcgen = VCGenerator::new().with_symbol_table(table);

    let func = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            verum_ast::ItemKind::Function(fd) if fd.name.as_str() == func_name => Some(fd.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("function '{func_name}' not found in test source"));

    let vcs = vcgen.generate_body_obligation_vcs(&func);

    let ctx = SmtContext::new();
    let verifier = HoareZ3Verifier::new(&ctx).with_timeout(30_000);

    for vc in vcs.iter() {
        let formula = vc.formula.simplify();
        if formula == Formula::True {
            continue;
        }
        let outcome = verifier
            .verify_labeled_formula(&formula)
            .expect("solver must give a verdict on these small formulas");
        if !outcome.valid {
            return (vcgen, Some(outcome));
        }
    }
    (vcgen, None)
}

#[test]
fn simultaneous_postconditions_keep_arguments_separate_from_the_call_result() {
    let source = r#"
fn first(x: Int, y: Int) -> Int ensures result == x { x }
fn zero(z: Int) -> Int requires z == 0 { z }
fn wrong(y: Int) -> Int requires y != 0 { let v = first(y, 0); zero(v) }
fn correct(y: Int) -> Int requires y == 0 { let v = first(y, 1); zero(v) }
fn named_result(result: Int) -> Int requires result == 0 {
    let v = first(result, 1);
    zero(v)
}
"#;
    // Before `first` is independently verified, even `correct` must not
    // rely on `first`'s unverified postcondition (T6049).
    let (vcgen, unverified_outcome) = discharge_body_obligations(source, "correct");
    assert!(
        unverified_outcome.is_some(),
        "unverified callee postcondition must not discharge caller precondition"
    );
    assert!(vcgen.unverified_postcondition_calls().contains(&verum_common::Text::from("first")));

    // Once `first` is independently verified, simultaneous argument
    // substitution separates caller args from `result`.
    assert!(discharge_body_obligations_with_verified(source, "wrong", &["first"]).1.is_some());
    for caller in ["correct", "named_result"] {
        let (_, invalid) = discharge_body_obligations_with_verified(source, caller, &["first"]);
        assert!(invalid.is_none(), "{caller}: {invalid:?}");
    }
}

#[test]
fn t6049_unverified_callee_postcondition_and_ensures_false_are_withheld() {
    let spoof_source = r#"
fn spoof(x: Int) -> Int ensures result == 1 { 0 }
fn caller() -> Int { let v = spoof(0); 1 / v }
"#;
    let (vcgen, invalid) = discharge_body_obligations(spoof_source, "caller");
    assert!(
        invalid.is_some(),
        "unverified spoof postcondition must not discharge 1 / v"
    );
    assert!(
        vcgen
            .unverified_postcondition_calls()
            .contains(&verum_common::Text::from("spoof")),
        "vcgen must record withheld postcondition calls"
    );

    let absurd_source = r#"
fn absurd(x: Int) -> Int ensures false { 0 }
fn caller() -> Int { let v = absurd(0); 1 / v }
"#;
    let (_, absurd_invalid) = discharge_body_obligations(absurd_source, "caller");
    assert!(
        absurd_invalid.is_some(),
        "unverified `ensures false` must never erase downstream obligations"
    );

    let attr_source = r#"
@ensures(result == 1)
fn attr_spoof(x: Int) -> Int { 0 }
fn caller() -> Int { let v = attr_spoof(0); 1 / v }
"#;
    let (_, attr_invalid) =
        discharge_body_obligations_with_verified(attr_source, "caller", &["attr_spoof"]);
    assert!(
        attr_invalid.is_some(),
        "unchecked `@ensures` attribute must never be promoted via clause postconditions"
    );
}

#[test]
fn t6049_duplicate_top_level_names_are_treated_as_ambiguous() {
    let dup_source = r#"
fn dup(x: Int) -> Int ensures result == 1 { 1 }
fn dup(x: Int) -> Int ensures result == 2 { 2 }
fn caller() -> Int { let v = dup(0); 1 / v }
"#;
    let module = FastParser::new()
        .parse_module_str(dup_source, FileId::new(0))
        .expect("parse");
    let mut table = VCGenerator::build_module_contract_table(&module);
    assert!(table.is_ambiguous_function("dup"));
    table.mark_postcondition_verified("dup");
    table.mark_clause_postcondition_verified("dup");
    assert!(
        table.verified_postcondition("dup").is_none(),
        "ambiguous function names must never be promoted to verified postconditions"
    );
}

#[test]
fn t6049_smt_verification_pass_respects_dependency_order_and_rejects_spoof_and_cycles() {
    use verum_verification::passes::SmtVerificationPass;
    use verum_verification::{VerificationContext, VerificationMode, VerificationPass};

    let forward_spoof = r#"
fn spoof(x: Int) -> Int ensures result == 1 { 0 }
fn caller() -> Int { let v = spoof(0); 1 / v }
"#;
    let reverse_spoof = r#"
fn caller() -> Int { let v = spoof(0); 1 / v }
fn spoof(x: Int) -> Int ensures result == 1 { 0 }
"#;
    let mutual_cycle = r#"
fn a(x: Int) -> Int ensures result == 1 { let v = b(x); 1 / v }
fn b(x: Int) -> Int ensures result == 1 { let v = a(x); 1 / v }
fn caller() -> Int { let v = a(0); 1 / v }
"#;
    let valid_reverse = r#"
fn caller() -> Int { let v = one(0); 1 / v }
fn one(x: Int) -> Int ensures result == 1 { 1 }
"#;

    let mut pass = SmtVerificationPass::new().with_timeout(5_000);

    for (label, src) in [
        ("forward_spoof", forward_spoof),
        ("reverse_spoof", reverse_spoof),
        ("mutual_cycle", mutual_cycle),
    ] {
        let module = FastParser::new()
            .parse_module_str(src, FileId::new(0))
            .expect("parse");
        let mut ctx = VerificationContext::new();
        ctx.push_scope(VerificationMode::proof(), label.into());
        let res = pass.run(&module, &mut ctx).expect("pass run");
        assert!(!res.success, "{label}: pass must fail");
        let caller_res = pass
            .results()
            .iter()
            .find(|r| r.function_name.as_str() == "caller")
            .unwrap_or_else(|| panic!("{label}: missing caller result"));
        assert!(
            caller_res.failed_count > 0,
            "{label}: caller must fail when callee postcondition is unverified (got {caller_res:?})"
        );
    }

    let valid_module = FastParser::new()
        .parse_module_str(valid_reverse, FileId::new(0))
        .expect("parse");
    let mut ctx = VerificationContext::new();
    ctx.push_scope(VerificationMode::proof(), "valid_reverse".into());
    let valid_res = pass.run(&valid_module, &mut ctx).expect("pass run");
    assert!(
        valid_res.success,
        "valid reverse-ordered callee must discharge before caller: {:?}",
        pass.results()
    );
    assert_eq!(pass.stats().failed, 0);
    assert_eq!(pass.stats().unknown, 0);
}

#[test]
fn free_callee_constant_cannot_be_bound_by_a_caller_parameter_or_let() {
    use verum_verification::vcgen::CONTRACT_EXTERNAL_PREFIX;
    let source = r#"
const LIMIT: Int = 10;
fn below(x: Int) -> Int requires x < LIMIT { x }
fn wrong(LIMIT: Int) -> Int requires LIMIT > 12 { below(11) }
fn local() -> Int { let LIMIT = 12; below(11) }
fn shadow(LIMIT: Int) -> Int requires LIMIT > 0 { LIMIT }
fn correct() -> Int { shadow(12) }
"#;
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(0))
        .expect("local constants and binders must parse");
    let table = VCGenerator::build_module_contract_table(&module);
    let external = format!("{CONTRACT_EXTERNAL_PREFIX}LIMIT");
    let below = table.get_function("below").unwrap();
    assert!(below.precondition.free_variables().iter().any(|v| v.name.as_str() == external.as_str()));
    for caller in ["wrong", "local"] {
        let (_, invalid) = discharge_body_obligations(source, caller);
        assert!(invalid.is_some(), "{caller}: callee constant escaped its scope");
    }
    assert!(discharge_body_obligations(source, "correct").1.is_none());
}

#[test]
fn t6132_early_return_guard_and_assert_hypothesis_and_negative_controls() {
    // Positive: early return guards division by zero, assert guards index bounds.
    let valid = r#"
fn safe_div(a: Int, b: Int) -> Int {
    if b == 0 { return 0; }
    a / b
}

fn safe_index(a: &[Int], b: &[Int]) -> Int {
    assert(a.len() == b.len());
    let mut sum = 0;
    for i in 0..a.len() {
        sum += a[i] + b[i];
    }
    sum
}
"#;
    assert!(
        discharge_body_obligations(valid, "safe_div").1.is_none(),
        "early return guard must discharge subsequent division"
    );
    assert!(
        discharge_body_obligations(valid, "safe_index").1.is_none(),
        "assert(a.len() == b.len()) must discharge b[i] bounds"
    );

    // Negative controls: flawed guard and missing assert must FAIL.
    let bad = r#"
fn unsafe_div(a: Int, b: Int) -> Int {
    if b == 1 { return 0; }
    a / b
}

fn unsafe_index(a: &[Int], b: &[Int]) -> Int {
    let mut sum = 0;
    for i in 0..a.len() {
        sum += a[i] + b[i];
    }
    sum
}
"#;
    assert!(
        discharge_body_obligations(bad, "unsafe_div").1.is_some(),
        "negative control: b == 1 early return must NOT discharge a / b"
    );
    assert!(
        discharge_body_obligations(bad, "unsafe_index").1.is_some(),
        "negative control: unasserted b[i] must fail bounds check"
    );
}

#[test]
fn t6132_match_early_return_and_range_loop_found_index_and_negative_controls() {
    let valid = r#"
fn guarded_match(tag: Int, args: &[Int]) -> Int {
    match tag {
        0 => {
            if args.len() != 1 { return -1; }
            args[0]
        }
        _ => {
            if args.len() != 2 { return -1; }
            args[0] + args[1]
        }
    }
}

fn find_item(items: &[Int], target: Int) -> Int {
    let mut found = items.len();
    for i in 0..items.len() {
        if items[i] == target {
            if found != items.len() { return -2; }
            found = i;
        }
    }
    if found == items.len() { return -1; }
    items[found]
}
"#;
    assert!(
        discharge_body_obligations(valid, "guarded_match").1.is_none(),
        "match arm early return must guard args[0]/args[1]"
    );
    assert!(
        discharge_body_obligations(valid, "find_item").1.is_none(),
        "range loop `found = i` + `found == len` guard must discharge items[found]"
    );

    let bad = r#"
fn bad_match(tag: Int, args: &[Int]) -> Int {
    match tag {
        0 => {
            if args.len() != 1 { return -1; }
            args[1]
        }
        _ => 0
    }
}

fn bad_find(items: &[Int], target: Int) -> Int {
    let mut found = items.len();
    for i in 0..items.len() {
        if items[i] == target {
            found = i;
        }
    }
    items[found]
}
"#;
    assert!(
        discharge_body_obligations(bad, "bad_match").1.is_some(),
        "negative control: args[1] when args.len() == 1 must fail"
    );
    assert!(
        discharge_body_obligations(bad, "bad_find").1.is_some(),
        "negative control: indexing items[found] without found == len check must fail"
    );
}

#[test]
fn t6132_try_operator_propagates_verified_is_ok_postcondition_and_rejects_unverified() {
    // Positive: callee proves `result.is_ok() => (0 <= idx && idx < len)`, caller uses `?`.
    let valid_src = r#"
fn check_idx(len: Int, idx: Int) -> Int
    ensures result.is_ok() => (0 <= idx && idx < len)
{
    if idx < 0 || idx >= len { return -1; }
    0
}

fn read_checked(buf: &[Int], idx: Int) -> Int {
    check_idx(buf.len(), idx)?;
    buf[idx]
}
"#;
    let module = FastParser::new()
        .parse_module_str(valid_src, FileId::new(0))
        .expect("parse");
    let mut table = VCGenerator::build_module_contract_table(&module);
    // Simulate verified callee postcondition (T6049 promotion).
    table.mark_clause_postcondition_verified("check_idx");
    let reader = module
        .items
        .iter()
        .find_map(|it| match &it.kind {
            verum_ast::ItemKind::Function(f) if f.name.as_str() == "read_checked" => Some(f),
            _ => None,
        })
        .unwrap();
    let mut vcgen = VCGenerator::new().with_symbol_table(table);
    let vcs = vcgen.generate_body_obligation_vcs(reader);
    assert!(!vcs.is_empty(), "expected bounds VC on buf[idx]");
    let ctx = SmtContext::new();
    let verifier = HoareZ3Verifier::new(&ctx).with_timeout(5_000);
    for vc in &vcs {
        let f = vc.formula.simplify();
        if f == Formula::True {
            continue;
        }
        let r = verifier.verify_labeled_formula(&f).expect("verify vc");
        assert!(r.valid, "verified check_idx? must discharge buf[idx]: {r:?}");
    }

    // Negative control 1: unverified callee postcondition must NOT discharge buf[idx].
    let unverified_table = VCGenerator::build_module_contract_table(&module);
    let mut vcgen_unv = VCGenerator::new().with_symbol_table(unverified_table);
    let vcs_unv = vcgen_unv.generate_body_obligation_vcs(reader);
    let mut saw_fail = false;
    for vc in &vcs_unv {
        let f = vc.formula.simplify();
        if f != Formula::True && !verifier.verify_labeled_formula(&f).expect("verify").valid {
            saw_fail = true;
        }
    }
    assert!(
        saw_fail,
        "negative control: unverified callee postcondition must NOT discharge `?` fallthrough"
    );

    // Negative control 2: off-by-one postcondition `idx <= len` must FAIL buf[idx].
    let off_by_one_src = r#"
fn check_idx(len: Int, idx: Int) -> Int
    ensures result.is_ok() => (0 <= idx && idx <= len)
{ 0 }
fn read_checked(buf: &[Int], idx: Int) -> Int {
    check_idx(buf.len(), idx)?;
    buf[idx]
}
"#;
    let mod2 = FastParser::new()
        .parse_module_str(off_by_one_src, FileId::new(0))
        .expect("parse");
    let mut table2 = VCGenerator::build_module_contract_table(&mod2);
    table2.mark_clause_postcondition_verified("check_idx");
    let reader2 = mod2
        .items
        .iter()
        .find_map(|it| match &it.kind {
            verum_ast::ItemKind::Function(f) if f.name.as_str() == "read_checked" => Some(f),
            _ => None,
        })
        .unwrap();
    let mut vcgen2 = VCGenerator::new().with_symbol_table(table2);
    let vcs2 = vcgen2.generate_body_obligation_vcs(reader2);
    let mut saw_fail2 = false;
    for vc in &vcs2 {
        let f = vc.formula.simplify();
        if f != Formula::True && !verifier.verify_labeled_formula(&f).expect("verify").valid {
            saw_fail2 = true;
        }
    }
    assert!(
        saw_fail2,
        "negative control: off-by-one idx <= len must NOT discharge buf[idx]"
    );

    // Also confirm Float `/` produces no integer DivisionByZero trap while Int `/` still does.
    let float_vs_int = r#"
fn float_ratio(x: Float, y: Float) -> Float {
    let d = x - y;
    x / d
}
fn int_ratio(x: Int, y: Int) -> Int {
    let d = x - y;
    x / d
}
"#;
    let (_, float_inv) = discharge_body_obligations(float_vs_int, "float_ratio");
    assert!(float_inv.is_none(), "IEEE-754 Float `/` has no integer trap");
    let (_, int_inv) = discharge_body_obligations(float_vs_int, "int_ratio");
    assert!(int_inv.is_some(), "negative control: unguarded Int `/` must fail");
}

#[test]
fn t6136_variant_payload_refinements_bvand_min_and_real_field_with_negative_controls() {
    // 1. Record-variant payload inline refinements flow into match arms (core_term.vr),
    //    while unrefined variants still fail the same precondition.
    let variant_src = r#"
type CoreTerm is
    | Var { index: Int{>= 0} }
    | Raw { index: Int };

fn require_nonneg(i: Int{>= 0}) -> Int { i }

fn ok_match(t: &CoreTerm) -> Int {
    match t {
        CoreTerm.Var { index } => require_nonneg(index),
        CoreTerm.Raw { index } => 0,
    }
}

fn bad_match(t: &CoreTerm) -> Int {
    match t {
        CoreTerm.Var { index } => 0,
        CoreTerm.Raw { index } => require_nonneg(index),
    }
}
"#;
    let (_, ok_inv) = discharge_body_obligations(variant_src, "ok_match");
    assert!(ok_inv.is_none(), "refined variant payload must discharge require_nonneg: {ok_inv:?}");
    let (_, bad_inv) = discharge_body_obligations(variant_src, "bad_match");
    assert!(bad_inv.is_some(), "negative control: unrefined variant payload MUST fail");

    // 2. Sound two's-complement bvand bounds (`r >= 0 => 0 <= (w & r) <= r`)
    //    plus `.min()` semantics (`a > 0 && b > 0 => a.min(b) > 0`).
    let bit_and_min_src = r#"
fn need_nonneg(w: Int{>= 0}) -> Int { w }

fn ok_bitand(w: Int) -> Int {
    need_nonneg(w & 127)
}

fn bad_bitand(w: Int, mask: Int) -> Int {
    need_nonneg(w & mask)
}

fn ok_min_div(rows: Int, workers: Int) -> Int
    requires rows > 0 && workers > 0
{
    let w = workers.min(rows);
    rows / w
}

fn bad_min_div(rows: Int, workers: Int) -> Int
    requires rows > 0 && workers >= 0
{
    let w = workers.min(rows);
    rows / w
}
"#;
    let (_, ok_ba) = discharge_body_obligations(bit_and_min_src, "ok_bitand");
    assert!(ok_ba.is_none(), "w & 127 >= 0 must discharge: {ok_ba:?}");
    let (_, bad_ba) = discharge_body_obligations(bit_and_min_src, "bad_bitand");
    assert!(bad_ba.is_some(), "negative control: arbitrary signed mask can be negative");
    let (_, ok_md) = discharge_body_obligations(bit_and_min_src, "ok_min_div");
    assert!(ok_md.is_none(), "positive .min() divisor must discharge: {ok_md:?}");
    let (_, bad_md) = discharge_body_obligations(bit_and_min_src, "bad_min_div");
    assert!(bad_md.is_some(), "negative control: workers >= 0 can make min == 0");

    // 3. Generic RealField & callable `where F: fn(Float) -> Float` float division,
    //    while `Int.abs()` divisor still requires integer non-zero proof.
    let field_div_src = r#"
fn ok_callable_div<F>(f: F, x: Float) -> Float
where F: fn(Float) -> Float
{
    let fx = f(x);
    let dfx = f(x + 1.0);
    x - fx / dfx
}

fn ok_realfield_div<T: RealField>(a: T, b: T) -> T {
    let r = a.hypot(b);
    a / r
}

fn bad_int_abs_div(a: Int, b: Int) -> Int {
    let d = b.abs();
    a / d
}
"#;
    let (_, ok_cb) = discharge_body_obligations(field_div_src, "ok_callable_div");
    assert!(ok_cb.is_none(), "F: fn(Float)->Float `/` has no integer trap: {ok_cb:?}");
    let (_, ok_rf) = discharge_body_obligations(field_div_src, "ok_realfield_div");
    assert!(ok_rf.is_none(), "T: RealField `/` is protocol Div, not integer trap: {ok_rf:?}");
    let (_, bad_ia) = discharge_body_obligations(field_div_src, "bad_int_abs_div");
    assert!(bad_ia.is_some(), "negative control: Int.abs() divisor can still be 0");

    // 4. Complex<Float> division uses componentwise IEEE-754 Float `/` (no integer trap),
    //    whereas Complex<Int> division still carries an integer trap obligation.
    let complex_div_src = r#"
fn ok_complex_float_div(a: Complex<Float>, b: Complex<Float>) -> Complex<Float> {
    a / b
}
fn bad_complex_int_div(a: Complex<Int>, b: Complex<Int>) -> Complex<Int> {
    a / b
}
"#;
    let (_, ok_cf) = discharge_body_obligations(complex_div_src, "ok_complex_float_div");
    assert!(ok_cf.is_none(), "Complex<Float> `/` has no integer trap: {ok_cf:?}");
    let (_, bad_ci) = discharge_body_obligations(complex_div_src, "bad_complex_int_div");
    assert!(bad_ci.is_some(), "negative control: Complex<Int> `/` must still require divisor != 0");
}

#[test]
fn t6138_forall_blame_rev_usize_checked_add_and_bool_eq_with_negative_controls() {
    // 1. Refuted obligation inside a `for` loop (universally quantified VC)
    //    must name the exact violated label (`division by zero`), not drop blame.
    let loop_div_src = r#"
fn bad_loop_div(layers: Int, interval: Int) -> Int
    requires layers > 0
{
    let mut count = 0;
    for i in 0..layers {
        if i % interval == 0 {
            count = count + 1;
        }
    }
    count
}
"#;
    let (vcgen, bad_outcome) = discharge_body_obligations(loop_div_src, "bad_loop_div");
    let outcome = bad_outcome.expect("interval == 0 in for loop must fail");
    let messages: Vec<String> = outcome
        .failed_labels
        .iter()
        .filter_map(|id| vcgen.obligation_meta(*id))
        .map(|m| format!("{} ({})", m.message, m.kind.description()))
        .collect();
    assert!(
        messages.iter().any(|m| m.contains("division by zero")),
        "refuted Forall VC must name division by zero label, got: {messages:?}"
    );

    // 2. `.rev()` range bounds, `USize` non-negativity, `checked_add` `?`,
    //    `Bool != (a == b)`, and `Field + StarRing` `.conj()` match division.
    let src = r#"
fn ok_rev_horner(xs: &[Float]) -> Float {
    let mut acc = 0.0;
    for i in (0..xs.len()).rev() {
        acc = acc + xs[i];
    }
    acc
}

fn bad_rev_oob(xs: &[Float]) -> Float {
    let mut acc = 0.0;
    for i in (0..xs.len() + 1).rev() {
        acc = acc + xs[i];
    }
    acc
}

fn require_nonneg(i: Int{>= 0}) -> Int { i }

fn ok_checked_add(index: Int{>= 0}, amount: Int) -> Int {
    if amount < 0 { return 0; }
    let shifted = index.checked_add(amount)?;
    require_nonneg(shifted)
}

fn bad_checked_add(index: Int{>= 0}, amount: Int) -> Int {
    let shifted = index.checked_add(amount)?;
    require_nonneg(shifted)
}

fn ok_bool_ne_eq(should_sync: Bool, completed: Int, steps: Int) -> Bool
    requires steps > 0
{
    if should_sync != (completed == steps - 1) {
        return false;
    }
    true
}

fn ok_field_conj_div<T: Field + StarRing>(d: T, flag: Bool) -> T {
    let denom = match flag {
        true => d.conj(),
        false => d,
    };
    d / denom
}

fn bad_int_match_div(d: Int, flag: Bool) -> Int {
    let denom = match flag {
        true => d,
        false => d,
    };
    10 / denom
}
"#;
    let (_, ok_rev) = discharge_body_obligations(src, "ok_rev_horner");
    assert!(ok_rev.is_none(), "valid .rev() indexing must discharge: {ok_rev:?}");
    let (_, bad_rev) = discharge_body_obligations(src, "bad_rev_oob");
    assert!(bad_rev.is_some(), "negative control: out-of-bounds .rev() MUST fail");

    let (_, ok_ca) = discharge_body_obligations(src, "ok_checked_add");
    assert!(ok_ca.is_none(), "guarded checked_add? must discharge nonneg: {ok_ca:?}");
    let (_, bad_ca) = discharge_body_obligations(src, "bad_checked_add");
    assert!(bad_ca.is_some(), "negative control: unguarded amount in checked_add? MUST fail");

    let (_, ok_bne) = discharge_body_obligations(src, "ok_bool_ne_eq");
    assert!(ok_bne.is_none(), "Bool != (a == b) must encode cleanly as Iff: {ok_bne:?}");

    let (_, ok_fc) = discharge_body_obligations(src, "ok_field_conj_div");
    assert!(ok_fc.is_none(), "Field+StarRing match .conj() `/` has no int trap: {ok_fc:?}");
    let (_, bad_im) = discharge_body_obligations(src, "bad_int_match_div");
    assert!(bad_im.is_some(), "negative control: Int match `/` must still require denom != 0");
}

#[test]
fn t6141_local_array_literal_len_matches_bounds_with_negative_control() {
    let src = r#"
fn ok_lanczos_loop(x: Float) -> Float {
    let coeffs = [1.0, 2.0, 3.0, 4.0];
    let mut ag = coeffs[0];
    for i in 1..coeffs.len() {
        ag = ag + coeffs[i] / (x + i as Float);
    }
    ag
}

fn bad_lanczos_oob(x: Float) -> Float {
    let coeffs = [1.0, 2.0, 3.0, 4.0];
    let mut ag = coeffs[0];
    for i in 1..coeffs.len() + 1 {
        ag = ag + coeffs[i] / (x + i as Float);
    }
    ag
}
"#;
    let (_, ok) = discharge_body_obligations(src, "ok_lanczos_loop");
    assert!(
        ok.is_none(),
        "for i in 1..coeffs.len() must resolve coeffs.len() to known literal length: {ok:?}"
    );
    let (_, bad) = discharge_body_obligations(src, "bad_lanczos_oob");
    assert!(
        bad.is_some(),
        "negative control: off-by-one 1..coeffs.len() + 1 MUST fail bounds check"
    );
}

#[test]
fn t6145_compound_assign_and_tuple_index_with_negative_controls() {
    let src = r#"
fn require_pos(v: Int{>= 1}) -> Int { v }

fn ok_sub_assign(n: Int{>= 2}) -> Int {
    let mut rem = n;
    rem -= 1;
    require_pos(rem)
}

fn bad_sub_assign(n: Int{>= 2}) -> Int {
    let mut rem = n;
    rem -= 2;
    require_pos(rem)
}

fn ok_loop_mul_add_assign(n: Int{>= 0}) -> Int{>= 1} {
    let mut res = 1;
    let mut i = 2;
    while i <= n
        invariant i >= 2 && res >= 1
    {
        res *= i;
        i += 1;
    }
    res
}

fn bad_loop_sub_assign(n: Int{>= 0}) -> Int{>= 1} {
    let mut res = 1;
    let mut i = 2;
    while i <= n
        invariant i >= 2 && res >= 1
    {
        res -= i;
        i += 1;
    }
    res
}

fn ok_div_assign(a: Int, d: Int{!= 0}) -> Int {
    let mut x = a;
    x /= d;
    x
}

fn bad_div_assign_zero(a: Int, d: Int) -> Int {
    let mut x = a;
    x /= d;
    x
}

fn extent(h: Int, k: Int) -> Int
    ensures result >= 1
{
    if h >= k { h - k + 1 } else { 1 }
}

fn ok_tuple_index(h: Int, kernel: (Int, Int)) -> Int {
    let rows = extent(h, kernel.0);
    require_pos(rows)
}

fn bad_tuple_index(h: Int, kernel: (Int, Int)) -> Int {
    let rows = extent(h, kernel.0);
    require_pos(rows - 1)
}
"#;
    assert!(
        discharge_body_obligations(src, "ok_sub_assign").1.is_none(),
        "rem -= 1 from n >= 2 implies rem >= 1"
    );
    assert!(
        discharge_body_obligations(src, "bad_sub_assign").1.is_some(),
        "negative control: rem -= 2 from n >= 2 admits rem == 0"
    );
    assert!(
        discharge_body_obligations(src, "ok_loop_mul_add_assign").1.is_none(),
        "res *= i; i += 1 preserves i >= 2 && res >= 1"
    );
    assert!(
        discharge_body_obligations(src, "bad_loop_sub_assign").1.is_some(),
        "negative control: res -= i violates res >= 1"
    );
    assert!(
        discharge_body_obligations(src, "ok_div_assign").1.is_none(),
        "x /= d with d != 0 must discharge"
    );
    assert!(
        discharge_body_obligations(src, "bad_div_assign_zero").1.is_some(),
        "negative control: x /= d with unconstrained d MUST fail div-by-zero"
    );
    assert!(
        discharge_body_obligations_with_verified(src, "ok_tuple_index", &["extent"])
            .1
            .is_none(),
        "kernel.0 must translate deterministically so verified postcondition flows"
    );
    assert!(
        discharge_body_obligations_with_verified(src, "bad_tuple_index", &["extent"])
            .1
            .is_some(),
        "negative control: rows - 1 admits 0 even with verified extent >= 1"
    );
}

#[test]
fn t6829_smt_scope_skips_are_not_proofs_and_levels_are_not_promoted() {
    use verum_verification::passes::SmtVerificationPass;
    use verum_verification::{
        VerificationContext, VerificationLevel, VerificationMode, VerificationPass,
    };

    let module = FastParser::new()
        .parse_module_str(
            r#"
fn wrong(x: Int) -> Int ensures result == 1 { 0 }
fn right(x: Int) -> Int ensures result == 1 { 1 }
"#,
            FileId::new(0),
        )
        .expect("parse");
    let mut pass = SmtVerificationPass::new().with_timeout(5_000);
    let mut ctx = VerificationContext::new();
    let runtime = pass.run(&module, &mut ctx).expect("runtime");
    assert!(runtime.success);
    assert_eq!(runtime.level, VerificationLevel::Runtime);
    assert_eq!(runtime.functions_verified, 0);
    assert_eq!(runtime.obligations_generated, 0);
    assert_eq!(pass.skipped_functions().len(), 2);
    assert_eq!(pass.stats().skipped, 0, "no generated VCs");
    assert_eq!(pass.stats().success_rate(), 0.0);
    assert_eq!(pass.stats().completion_rate(), 0.0);

    ctx.push_scope(VerificationMode::proof(), "proof".into());
    let proof = pass.run(&module, &mut ctx).expect("proof");
    assert!(!proof.success);
    assert_eq!(proof.level, VerificationLevel::Proof);
    assert_eq!(proof.functions_verified, 1);
    assert!(pass.skipped_functions().is_empty());
    assert_eq!(pass.stats().failed, 1);
    assert_eq!(pass.stats().proven, 1);
    assert!(pass.unresolved_vcs().is_empty());

    let valid = FastParser::new()
        .parse_module_str("fn one() -> Int ensures result == 1 { 1 }", FileId::new(0))
        .expect("parse");
    for level in [VerificationLevel::Static, VerificationLevel::Proof] {
        let mut ctx = VerificationContext::new();
        ctx.push_scope(VerificationMode::new(level), "valid".into());
        let result = pass.run(&valid, &mut ctx).expect("valid");
        assert!(result.success);
        assert_eq!(result.level, level);
        assert_eq!(result.functions_verified, 1);
        assert_eq!(pass.stats().completion_rate(), 1.0);
    }
}

#[test]
fn t6829_smt_translation_error_is_neither_proof_nor_refutation() {
    use verum_verification::passes::{SmtVerificationPass, VCStatus};
    use verum_verification::{
        VerificationContext, VerificationLevel, VerificationMode, VerificationPass, WPError,
    };

    // Deliberately bypass type checking at this library boundary. A Bool
    // ordering operand makes translation fail without relying on a timeout.
    let module = FastParser::new()
        .parse_module_str(
            "fn broken(x: Int) -> Int ensures x < true { x }",
            FileId::new(0),
        )
        .expect("parse");
    let mut pass = SmtVerificationPass::new();
    for level in [VerificationLevel::Proof, VerificationLevel::Static] {
        let mut ctx = VerificationContext::new();
        ctx.push_scope(VerificationMode::new(level), "broken".into());
        let result = pass.run(&module, &mut ctx).expect("pass");
        assert!(!result.success);
        assert_eq!(result.level, level);
        assert_eq!(result.functions_verified, 0);
        assert_eq!(pass.stats().failed, 0);
        assert_eq!(pass.stats().unknown, 1);
        assert_eq!(pass.stats().completion_rate(), 0.0);
        assert!(matches!(pass.unresolved_vcs(), [(0, 0, WPError::TypeError(_))]));
        let vc = &pass.results()[0].vc_results[0];
        assert_eq!(vc.status, VCStatus::Unknown);
        assert!(vc.counterexample.is_none());
    }
    let mut runtime = VerificationContext::new();
    pass.run(&module, &mut runtime).expect("runtime");
    assert!(pass.unresolved_vcs().is_empty());
    assert_eq!(pass.skipped_functions().len(), 1);
}

#[test]
fn t6829_smt_kernel_rejection_counts_each_decided_refinement() {
    use verum_verification::passes::{SmtVerificationPass, VCStatus};
    use verum_verification::{VerificationContext, VerificationMode, VerificationPass};

    // The second predicate exceeds the modal rank of Int. Neither
    // preamble result establishes the body or its postcondition.
    let module = FastParser::new()
        .parse_module_str(
            "fn mixed(a: Int{p}, b: Int{p.box().box()}) -> Int ensures result == 1 { 1 }",
            FileId::new(0),
        )
        .expect("parse");
    let mut pass = SmtVerificationPass::new();
    let mut ctx = VerificationContext::new();
    ctx.push_scope(VerificationMode::proof(), "mixed".into());
    let result = pass.run(&module, &mut ctx).expect("pass");
    assert!(!result.success);
    assert_eq!(result.functions_verified, 0);
    let row = &pass.results()[0];
    assert_eq!(row.vc_count, 2);
    assert_eq!(row.vc_results[0].status, VCStatus::Valid);
    assert_eq!(row.vc_results[1].status, VCStatus::Invalid);
    assert_eq!(
        (row.proven_count, row.failed_count, row.unknown_count),
        (1, 1, 0)
    );
    assert_eq!(pass.stats().completion_rate(), 1.0);
    assert_eq!(pass.stats().success_rate(), 0.5);
}
