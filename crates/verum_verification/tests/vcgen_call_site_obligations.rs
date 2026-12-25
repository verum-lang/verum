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
