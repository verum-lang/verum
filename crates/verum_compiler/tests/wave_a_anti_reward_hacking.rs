#![cfg(test)]

//! Wave A (Phase 2) — Anti-Reward-Hacking Enforcement, Corpora Alignment,
//! AP-041..046 PhaseInputs Wiring, and Diagnostic Span Regression Suite.
//!
//! Every verification gate in this file pairs **valid positive controls**
//! with **adversarial semantic negative controls** (`ARH-001..004`,
//! `admit`/`sorry` fail-closed, `AP-041..046`, diagnostic span resolution,
//! and Verum-idiomatic contract diagnostics).

use std::io::Write;
use std::path::PathBuf;
use tempfile::NamedTempFile;

use verum_ast::{FileId, ItemKind, Span};
use verum_common::{List, Text};
use verum_compiler::options::VerifyStrategy;
use verum_compiler::phases::contract_verification::ContractVerificationPhase;
use verum_compiler::phases::contract_verification_diagnostics::ContractVerificationDiagnostic;
use verum_compiler::phases::proof_verification::{
    ProofEvidence, ProofVerificationPolicy, ProofVerificationResult,
    verify_proof_body_with_policy,
};
use verum_compiler::phases::{
    CompilationPhase, ExecutionTier, LanguageProfile, OptimizationLevel, PhaseContext, PhaseData,
    PhaseInput, VerifyMode as PhaseVerifyMode, ast_span_to_diagnostic_span,
};
use verum_compiler::verify_cmd::VerifyCommand;
use verum_compiler::{CompilationPipeline, CompilerOptions, Session, VerifyMode};
use verum_diagnostics::Severity;
use verum_fast_parser::VerumParser;
use verum_smt::FailureCategory;
use verum_smt::context::Context as SmtContext;
use verum_smt::proof_search::ProofSearchEngine;
use verum_verification::contract_honesty::{check_axiom_honesty, check_theorem_honesty};

// =============================================================================
// Helpers
// =============================================================================

fn create_temp_source(source: &str) -> NamedTempFile {
    let mut file = NamedTempFile::new().expect("temp file");
    write!(file, "{}", source).expect("write temp file");
    file
}

fn parse_module_str(source: &str) -> verum_ast::Module {
    let parser = VerumParser::new();
    parser
        .parse_module_str(source, FileId::new(901))
        .expect("source must parse cleanly")
}

fn check_pipeline_with_opts(
    source: &str,
    configure: impl FnOnce(&mut CompilerOptions),
) -> (bool, List<(Text, Text)>, List<(Text, Text)>) {
    let full = format!("@no_implicit_prelude module test.wave_a;\n{source}");
    check_raw_module_with_opts(&full, configure)
}

fn check_raw_module_with_opts(
    source: &str,
    configure: impl FnOnce(&mut CompilerOptions),
) -> (bool, List<(Text, Text)>, List<(Text, Text)>) {
    let temp = create_temp_source(source);
    let mut opts = CompilerOptions {
        input: temp.path().to_path_buf(),
        output: PathBuf::from("/tmp/wave_a_test.out"),
        verify_mode: VerifyMode::Proof,
        ..Default::default()
    };
    configure(&mut opts);
    let mut session = Session::new(opts);
    let mut pipeline = CompilationPipeline::new(&mut session);
    let ok = pipeline.run_check_only().is_ok() && !session.has_errors();

    let mut errors: List<(Text, Text)> = List::new();
    let mut warnings: List<(Text, Text)> = List::new();
    for d in session.diagnostics().iter() {
        let code = Text::from(d.code().unwrap_or(""));
        let msg = Text::from(d.message());
        match d.severity() {
            Severity::Error => errors.push((code, msg)),
            Severity::Warning => warnings.push((code, msg)),
            _ => {}
        }
    }
    (ok, errors, warnings)
}

fn run_contract_phase_on_source(
    source: &str,
) -> Result<List<verum_diagnostics::Diagnostic>, List<verum_diagnostics::Diagnostic>> {
    let module = parse_module_str(source);
    let phase = ContractVerificationPhase::new();
    let mut modules = List::new();
    modules.push(module);
    let input = PhaseInput {
        data: PhaseData::AstModules(modules),
        context: PhaseContext {
            profile: LanguageProfile::Application,
            target_tier: ExecutionTier::Interpreter,
            verify_mode: PhaseVerifyMode::Proof,
            opt_level: OptimizationLevel::O0,
        },
    };
    phase.execute(input).map(|out| out.warnings)
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

// =============================================================================
// 1. ContractVerificationPhase — ARH-001..004 positive + negative controls
// =============================================================================

#[test]
fn contract_phase_accepts_substantive_contract_positive_control() {
    let source = r#"
        fn positive_inc(x: Int) -> Int
            requires x > 0
            ensures result > x
        {
            x + 1
        }
    "#;
    let outcome = run_contract_phase_on_source(source);
    assert!(
        outcome.is_ok(),
        "substantive non-vacuous contract must pass ContractVerificationPhase: {:?}",
        outcome
    );
}

#[test]
fn contract_phase_rejects_arh_002_vacuous_ensures_true() {
    let source = r#"
        fn vacuous_fn(x: Int) -> Int
            requires x > 0
            ensures true
        {
            x
        }
    "#;
    let err = run_contract_phase_on_source(source)
        .expect_err("ARH-002 vacuous `ensures true` must fail closed");
    assert!(
        err.iter().any(|d| d.code() == Some("E500") && d.message().contains("ARH-002")),
        "expected E500 with ARH-002, got: {:?}",
        err
    );
}

#[test]
fn contract_phase_rejects_arh_002_reflexive_tautology() {
    let source = r#"
        fn reflexive_fn(x: Int) -> Int
            ensures x == x
        {
            x
        }
    "#;
    let err = run_contract_phase_on_source(source)
        .expect_err("ARH-002 reflexive `ensures x == x` must fail closed");
    assert!(
        err.iter().any(|d| d.code() == Some("E500") && d.message().contains("ARH-002")),
        "expected E500 with ARH-002, got: {:?}",
        err
    );
}

#[test]
fn contract_phase_rejects_arh_003_assumption_echoing() {
    let source = r#"
        fn echo_fn(x: Int) -> Int
            requires x > 0
            ensures x > 0
        {
            x
        }
    "#;
    let err = run_contract_phase_on_source(source)
        .expect_err("ARH-003 assumption echoing `requires x > 0; ensures x > 0` must fail closed");
    assert!(
        err.iter().any(|d| d.code() == Some("E500") && d.message().contains("ARH-003")),
        "expected E500 with ARH-003, got: {:?}",
        err
    );
}

#[test]
fn contract_phase_rejects_arh_004_contradictory_precondition() {
    let source = r#"
        fn dead_fn(x: Int) -> Int
            requires x > 5 && x <= 5
            ensures result == 42
        {
            x
        }
    "#;
    let err = run_contract_phase_on_source(source)
        .expect_err("ARH-004 contradictory precondition must fail closed");
    assert!(
        err.iter().any(|d| d.code() == Some("E500") && d.message().contains("ARH-004")),
        "expected E500 with ARH-004, got: {:?}",
        err
    );
}

#[test]
fn contract_phase_rejects_vacuous_theorem_and_axiom() {
    let source = r#"
        axiom bogus(x: Int) -> Bool
            ensures true;

        theorem bogus_thm(x: Int)
            ensures true
        proof by auto;
    "#;
    let err = run_contract_phase_on_source(source)
        .expect_err("vacuous axiom and theorem must fail closed in ContractVerificationPhase");
    assert!(
        err.len() >= 2,
        "expected diagnostics for both axiom and theorem, got: {:?}",
        err
    );
    assert!(
        err.iter().all(|d| d.code() == Some("E500")),
        "all honesty errors must carry canonical code E500: {:?}",
        err
    );
}

// =============================================================================
// 2. proof_verification::verify_proof_body_with_policy
// =============================================================================

#[test]
fn proof_policy_strict_positive_and_negative_controls() {
    let module = parse_module_str(
        r#"
        theorem good_inc(x: Int)
            requires x > 0 && x < 1000
            ensures x + 1 > 1
        proof by auto;

        theorem admitted_hole(x: Int)
            requires x > 0
            ensures x > 100
        proof by admit;

        theorem sorried_hole(x: Int)
            requires x > 0
            ensures x > 100
        proof by sorry;

        theorem vacuous_taut(x: Int)
            ensures true
        proof by auto;

        theorem echoed_req(b: Bool)
            requires b
            ensures b
        proof by assumption;
        "#,
    );

    let smt_ctx = SmtContext::new();
    let aliases = std::collections::HashMap::new();

    for item in &module.items {
        let ItemKind::Theorem(thm) = &item.kind else {
            continue;
        };
        let mut engine = ProofSearchEngine::new();
        match thm.name.as_str() {
            "good_inc" => {
                let res = verify_proof_body_with_policy(
                    &mut engine,
                    &smt_ctx,
                    thm,
                    &aliases,
                    None,
                    Some(&module),
                    &Default::default(),
                    ProofVerificationPolicy::strict(),
                );
                assert!(
                    matches!(
                        res,
                        ProofVerificationResult::Verified(ref s)
                            if s.evidence == ProofEvidence::TacticDischarge
                    ),
                    "positive control `good_inc` must verify under strict policy: {:?}",
                    res
                );
            }
            "admitted_hole" | "sorried_hole" => {
                // Negative control under strict policy: MUST fail closed!
                let strict_res = verify_proof_body_with_policy(
                    &mut engine,
                    &smt_ctx,
                    thm,
                    &aliases,
                    None,
                    Some(&module),
                    &Default::default(),
                    ProofVerificationPolicy::strict(),
                );
                assert!(
                    matches!(strict_res, ProofVerificationResult::Failed { .. }),
                    "`{}` must fail closed under strict policy, got: {:?}",
                    thm.name.as_str(),
                    strict_res
                );

                // Explicit draft opt-in: succeeds with Admitted evidence.
                let mut draft_engine = ProofSearchEngine::new();
                let draft_res = verify_proof_body_with_policy(
                    &mut draft_engine,
                    &smt_ctx,
                    thm,
                    &aliases,
                    None,
                    Some(&module),
                    &Default::default(),
                    ProofVerificationPolicy::draft(),
                );
                assert!(
                    matches!(
                        draft_res,
                        ProofVerificationResult::Verified(ref s)
                            if s.evidence == ProofEvidence::Admitted
                    ),
                    "`{}` must record Admitted under draft policy, got: {:?}",
                    thm.name.as_str(),
                    draft_res
                );
            }
            "vacuous_taut" | "echoed_req" => {
                let strict_res = verify_proof_body_with_policy(
                    &mut engine,
                    &smt_ctx,
                    thm,
                    &aliases,
                    None,
                    Some(&module),
                    &Default::default(),
                    ProofVerificationPolicy::strict(),
                );
                assert!(
                    matches!(strict_res, ProofVerificationResult::Failed { .. }),
                    "negative control `{}` must fail closed under strict policy, got: {:?}",
                    thm.name.as_str(),
                    strict_res
                );
            }
            other => panic!("unexpected theorem {other}"),
        }
    }
}

// =============================================================================
// 3. CompilationPipeline (theorem_proofs.rs) — release/strict fail-closed gates
// =============================================================================

#[test]
fn pipeline_release_rejects_admit_and_sorry_unless_draft_opted_in() {
    let admit_src = r#"
        theorem unproved_claim(x: Int)
            requires x > 0
            ensures x > 100
        proof by admit;
    "#;
    let (ok, errors, _) = check_pipeline_with_opts(admit_src, |opts| {
        opts.optimization_level = 2; // release mode
    });
    assert!(
        !ok && errors.iter().any(|(c, _)| c.as_str() == "E0319"),
        "release mode MUST fail closed on `proof by admit` with E0319; ok={ok}, errors={errors:?}"
    );

    let sorry_src = r#"
        theorem unproved_sorry(x: Int)
            requires x > 0
            ensures x > 100
        proof by sorry;
    "#;
    let (ok_s, errors_s, _) = check_pipeline_with_opts(sorry_src, |opts| {
        opts.verify_strategy = VerifyStrategy::Thorough;
    });
    assert!(
        !ok_s && errors_s.iter().any(|(c, _)| c.as_str() == "E0319"),
        "Thorough verification strategy MUST fail closed on `proof by sorry` with E0319; ok={ok_s}, errors={errors_s:?}"
    );

    // Explicit draft opt-in via `@draft` attribute permits admit with W0319 warning.
    let draft_attr_src = r#"
        @draft
        theorem wip_claim(x: Int)
            requires x > 0
            ensures x > 100
        proof by admit;
    "#;
    let (ok_d, errors_d, warnings_d) = check_pipeline_with_opts(draft_attr_src, |opts| {
        opts.optimization_level = 2;
    });
    assert!(
        ok_d && errors_d.is_empty() && warnings_d.iter().any(|(c, _)| c.as_str() == "W0319"),
        "@draft opt-in must permit admit in release mode with W0319 warning; ok={ok_d}, errors={errors_d:?}, warnings={warnings_d:?}"
    );

    // Explicit draft opt-in via `--cfg draft` permits admit with W0319 warning.
    let (ok_cfg, errors_cfg, warnings_cfg) = check_pipeline_with_opts(admit_src, |opts| {
        opts.optimization_level = 2;
        opts.cfg_features.push(Text::from("draft"));
    });
    assert!(
        ok_cfg && errors_cfg.is_empty() && warnings_cfg.iter().any(|(c, _)| c.as_str() == "W0319"),
        "cfg feature `draft` must permit admit with W0319; ok={ok_cfg}, errors={errors_cfg:?}, warnings={warnings_cfg:?}"
    );
}

#[test]
fn pipeline_rejects_arh_001_002_003_004_in_strict_mode_and_accepts_valid_theorem() {
    let valid_src = r#"
        theorem monotone_succ(x: Int)
            requires x > 0 && x < 1000
            ensures x + 1 > 1
        proof by auto;
    "#;
    let (ok_v, err_v, _) = check_pipeline_with_opts(valid_src, |opts| {
        opts.optimization_level = 2;
    });
    assert!(
        ok_v && err_v.is_empty(),
        "valid theorem must pass release verification: errors={err_v:?}"
    );

    for (label, bad_src, expected_rule) in [
        (
            "ARH-001 defaulted true",
            "theorem t_true(): true proof by auto;",
            "ARH-001",
        ),
        (
            "ARH-002 ensures true",
            "theorem t_vac(x: Int) requires x > 0 ensures true proof by auto;",
            "ARH-002",
        ),
        (
            "ARH-003 assumption echo",
            "theorem t_echo(b: Bool) requires b ensures b proof by assumption;",
            "ARH-003",
        ),
        (
            "ARH-004 contradictory requires",
            "theorem t_contra(x: Int) requires x > 5 && x <= 5 ensures x == 42 proof by auto;",
            "ARH-004",
        ),
    ] {
        let (ok, errors, _) = check_pipeline_with_opts(bad_src, |opts| {
            opts.optimization_level = 2;
        });
        assert!(
            !ok && errors
                .iter()
                .any(|(c, m)| c.as_str() == "E500" && m.as_str().contains(expected_rule)),
            "{label}: expected E500 containing {expected_rule}, got ok={ok}, errors={errors:?}"
        );
    }
}

// =============================================================================
// 4. VerifyCommand (verify_cmd.rs) — positive + negative controls
// =============================================================================

#[test]
fn verify_cmd_enforces_contract_honesty_and_strict_admit_rejection() {
    let src = r#"
        @no_implicit_prelude module test.verify_wave_a;

        fn good_inc(x: Int) -> Int
            requires x > 0
            ensures result > x
        {
            x + 1
        }

        fn vacuous_fn(x: Int) -> Int
            requires x > 0
            ensures true
        {
            x
        }

        fn echo_fn(x: Int) -> Int
            requires x > 0
            ensures x > 0
        {
            x
        }

        theorem good_thm(x: Int)
            requires x > 0 && x < 1000
            ensures x + 1 > 1
        proof by auto;

        theorem admitted_thm(x: Int)
            requires x > 0
            ensures x > 100
        proof by admit;
    "#;
    let temp = create_temp_source(src);
    let opts = CompilerOptions {
        input: temp.path().to_path_buf(),
        output: PathBuf::from("/tmp/wave_a_verify_cmd.out"),
        verify_mode: VerifyMode::Proof,
        verify_strategy: VerifyStrategy::Thorough,
        ..Default::default()
    };
    let mut session = Session::new(opts);
    let mut cmd = VerifyCommand::new(&mut session);
    let report = cmd.run_to_report(None).expect("report generation");

    let json = report.to_json();
    let status_of = |key: &str| -> String {
        json.results
            .iter()
            .find(|r| r.function == key)
            .map(|r| r.status.clone())
            .unwrap_or_else(|| panic!("missing result for `{key}` in {:?}", json.results))
    };

    assert_eq!(
        status_of("good_inc"),
        "proved",
        "positive control `good_inc` must prove: {:?}",
        json.results
    );
    assert_eq!(
        status_of("theorem good_thm"),
        "tactic_checked",
        "positive control `good_thm` must discharge: {:?}",
        json.results
    );
    assert_eq!(
        status_of("vacuous_fn"),
        "failed",
        "negative control `vacuous_fn` (ARH-002) must fail: {:?}",
        json.results
    );
    assert_eq!(
        status_of("echo_fn"),
        "failed",
        "negative control `echo_fn` (ARH-003) must fail: {:?}",
        json.results
    );
    assert_eq!(
        status_of("theorem admitted_thm"),
        "failed",
        "negative control `admitted_thm` must fail closed under Thorough strategy: {:?}",
        json.results
    );
}

// =============================================================================
// 5. AP-041..046 live PhaseInputs wiring via ats_v_phase
// =============================================================================

#[test]
fn ats_v_phase_populates_ap_041_through_046_with_positive_and_negative_controls() {
    let has_ap = |errs: &List<(Text, Text)>, warns: &List<(Text, Text)>, code: &str| -> bool {
        errs.iter()
            .chain(warns.iter())
            .any(|(c, m)| c.as_str() == code || m.as_str().contains(code))
    };

    // Positive control: clean strict module triggers ZERO AP-041..046 diagnostics
    // and zero @arch_module parse errors.
    let clean = r#"
        @arch_module(
            strict = true,
            lifecycle = Lifecycle.Definition,
            cve_closure_C = test.clean_honest.honest_non_vacuity_witness,
            cve_closure_V_strategy = VerifyStrategy.certified,
            cve_closure_E = test.clean_honest.positive_case
        )
        @no_implicit_prelude
        module test.clean_honest;

        public type HonestWitness is {
            evidence_tag: Text,
        };

        public fn honest_non_vacuity_witness() -> HonestWitness {
            HonestWitness { evidence_tag: "checked" }
        }

        fn guarded_inc(x: Int) -> Int
            requires x > 0 && x < 1000
            ensures result > x
        {
            x + 1
        }

        @kernel_discharge("kernel_arch_anti_pattern_check")
        public axiom valid_kernel_bridge() -> Bool
            ensures true;

        @test
        fn positive_case() -> Int { 1 }

        @test
        fn rejects_invalid_case() -> Int { 0 }
    "#;
    let (_, clean_errs, clean_warns) = check_raw_module_with_opts(clean, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    for (code, msg) in clean_errs.iter().chain(clean_warns.iter()) {
        assert!(
            !msg.as_str().contains("@arch_module parse error"),
            "clean strict fixture must parse without @arch_module parse error: ({code}, {msg})"
        );
        assert!(
            !code.as_str().starts_with("ATS-V-AP-04") && !msg.as_str().contains("ATS-V-AP-04"),
            "clean positive control must NOT emit AP-041..046: ({code}, {msg})"
        );
    }

    // Negative control AP-041: vacuous contract
    let ap041 = r#"
        @arch_module(lifecycle = Lifecycle.Definition)
        @no_implicit_prelude
        module test.ap041;
        fn vac(x: Int) -> Int ensures true { x }
    "#;
    let (_, e41, w41) = check_raw_module_with_opts(ap041, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    assert!(
        has_ap(&e41, &w41, "ATS-V-AP-041"),
        "expected ATS-V-AP-041; errs={e41:?}, warns={w41:?}"
    );

    // Negative control AP-042: silent admit leak without @draft
    let ap042 = r#"
        @arch_module(lifecycle = Lifecycle.Definition)
        @no_implicit_prelude
        module test.ap042;
        theorem leaky(x: Int) requires x > 0 ensures x > 100 proof by admit;
    "#;
    let (_, e42, w42) = check_raw_module_with_opts(ap042, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    assert!(
        has_ap(&e42, &w42, "ATS-V-AP-042"),
        "expected ATS-V-AP-042; errs={e42:?}, warns={w42:?}"
    );

    // Negative control AP-043: bare Bool witness field
    let ap043 = r#"
        @arch_module(lifecycle = Lifecycle.Definition)
        @no_implicit_prelude
        module test.ap043;
        public type FakeProofWitness is {
            has_universal_property: Bool,
        };
    "#;
    let (_, e43, w43) = check_raw_module_with_opts(ap043, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    assert!(
        has_ap(&e43, &w43, "ATS-V-AP-043"),
        "expected ATS-V-AP-043; errs={e43:?}, warns={w43:?}"
    );

    // Negative control AP-044: strict module with requires and no non-vacuity witness
    let ap044 = r#"
        @arch_module(
            strict = true,
            lifecycle = Lifecycle.Definition,
            cve_closure_C = test.ap044.guarded,
            cve_closure_V_strategy = VerifyStrategy.certified,
            cve_closure_E = test.ap044.guarded
        )
        @no_implicit_prelude
        module test.ap044;
        fn guarded(x: Int) -> Int requires x > 0 ensures result > x { x + 1 }
    "#;
    let (_, e44, w44) = check_raw_module_with_opts(ap044, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    assert!(
        has_ap(&e44, &w44, "ATS-V-AP-044"),
        "expected ATS-V-AP-044; errs={e44:?}, warns={w44:?}"
    );

    // Negative control AP-045: unknown @kernel_discharge intrinsic
    let ap045 = r#"
        @arch_module(lifecycle = Lifecycle.Definition)
        @no_implicit_prelude
        module test.ap045;
        @kernel_discharge("kernel_made_up_uncertified_intrinsic")
        public axiom bogus_bridge() -> Bool ensures true;
    "#;
    let (_, e45, w45) = check_raw_module_with_opts(ap045, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    assert!(
        has_ap(&e45, &w45, "ATS-V-AP-045"),
        "expected ATS-V-AP-045; errs={e45:?}, warns={w45:?}"
    );

    // Negative control AP-046: strict test module with zero semantic negative controls
    let ap046 = r#"
        @arch_module(
            strict = true,
            lifecycle = Lifecycle.Definition,
            cve_closure_C = test.ap046.only_positive_case,
            cve_closure_V_strategy = VerifyStrategy.certified,
            cve_closure_E = test.ap046.only_positive_case
        )
        @no_implicit_prelude
        module test.ap046;
        @test
        fn only_positive_case() -> Int { 1 }
    "#;
    let (_, e46, w46) = check_raw_module_with_opts(ap046, |opts| {
        opts.verify_mode = VerifyMode::Runtime;
    });
    assert!(
        has_ap(&e46, &w46, "ATS-V-AP-046"),
        "expected ATS-V-AP-046; errs={e46:?}, warns={w46:?}"
    );
}

// =============================================================================
// 6. Diagnostic span fallback & Verum-idiomatic contract diagnostics
// =============================================================================

#[test]
fn ast_span_fallback_resolves_registered_files_instead_of_unknown_1_1() {
    let file_id = FileId::new(77_421);
    verum_common::register_source_file(
        file_id,
        "wave_a_span_probe.vr",
        "fn first() {}\nfn second(x: Int) -> Int { x }\n",
    );
    // Byte offset 14 is line 2, col 1 (`fn second`).
    let ast_span = Span::new(14, 23, file_id);
    let diag_span = ast_span_to_diagnostic_span(ast_span, None);
    assert_eq!(diag_span.file.as_str(), "wave_a_span_probe.vr");
    assert_eq!(diag_span.line, 2);
    assert_eq!(diag_span.column, 1);

    // Dummy span resolves to <generated>:1:1 rather than <unknown>:1:1.
    let dummy_diag = ast_span_to_diagnostic_span(Span::dummy(), None);
    assert_eq!(dummy_diag.file.as_str(), "<generated>");
    assert_eq!(dummy_diag.line, 1);
    assert_eq!(dummy_diag.column, 1);
}

#[test]
fn contract_diagnostics_use_canonical_codes_and_verum_idiomatic_text() {
    let err_diag = ContractVerificationDiagnostic::unsatisfiable_precondition("f", Span::dummy());
    assert_eq!(err_diag.code(), Some("E500"));

    let warn_diag =
        ContractVerificationDiagnostic::timeout("f", "postcondition", 500, Span::dummy());
    assert_eq!(warn_diag.code(), Some("W0500"));

    for cat in [
        FailureCategory::ArithmeticOverflow,
        FailureCategory::NullDereference,
        FailureCategory::IndexOutOfBounds,
    ] {
        let diag =
            ContractVerificationDiagnostic::with_suggestions("f", "postcondition", cat, Span::dummy());
        assert_eq!(diag.code(), Some("W0500"));
        let rendered = format!("{:?}", diag);
        assert!(
            !rendered.contains("Int::MAX"),
            "Rust-ism `Int::MAX` leaked into diagnostic: {rendered}"
        );
        assert!(
            !rendered.contains("Maybe/Option"),
            "Rust-ism `Option` leaked into diagnostic: {rendered}"
        );
        assert!(
            !rendered.contains("list.length"),
            "Non-Verum `list.length` leaked into diagnostic: {rendered}"
        );
    }

    let parse_diag =
        ContractVerificationDiagnostic::parse_error("f", "expected expr", Span::dummy());
    assert_eq!(parse_diag.code(), Some("E500"));
    assert!(
        !format!("{:?}", parse_diag).contains("requires x > 0, ensures"),
        "comma-separated contract hint should use Verum semicolon syntax"
    );
}

// =============================================================================
// 7. Aligned stdlib .vr modules — zero ARH-001..004 & full 46-pattern roster
// =============================================================================

#[test]
fn aligned_stdlib_math_interop_modules_have_zero_honesty_violations() {
    let root = workspace_root();
    let parser = VerumParser::new();

    for (idx, rel) in [
        "core/math/frameworks/diakrisis.vr",
        "core/theory_interop/bridges/oc_dc_bridge.vr",
        "core/math/strata.vr",
        "core/math/absolute_layer.vr",
    ]
    .iter()
    .enumerate()
    {
        let path = root.join(rel);
        let src = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let module = parser
            .parse_module_str(&src, FileId::new(8000 + idx as u32))
            .unwrap_or_else(|e| panic!("failed to parse {rel}: {e:?}"));

        for item in &module.items {
            match &item.kind {
                ItemKind::Axiom(ax) => {
                    let violations = check_axiom_honesty(ax);
                    assert!(
                        violations.is_empty(),
                        "{rel}: axiom `{}` has contract honesty violations: {:?}",
                        ax.name.as_str(),
                        violations
                    );
                }
                ItemKind::Theorem(thm) | ItemKind::Lemma(thm) | ItemKind::Corollary(thm) => {
                    let violations = check_theorem_honesty(thm);
                    assert!(
                        violations.is_empty(),
                        "{rel}: theorem `{}` has contract honesty violations: {:?}",
                        thm.name.as_str(),
                        violations
                    );
                }
                _ => {}
            }
        }
    }

    // Verify core/architecture/anti_patterns.vr mirrors all 46 canonical codes.
    let ap_src = std::fs::read_to_string(root.join("core/architecture/anti_patterns.vr"))
        .expect("read anti_patterns.vr");
    for variant in [
        "VacuousContract",
        "SilentAdmitLeak",
        "BareBoolWitnessField",
        "MissingNonVacuityWitness",
        "UncertifiedBuiltinOrAxiom",
        "MissingNegativeControl",
    ] {
        assert!(
            ap_src.contains(&format!("| {variant}")),
            "core/architecture/anti_patterns.vr missing variant `{variant}`"
        );
    }
    for n in 41..=46 {
        let code = format!("ATS-V-AP-{n:03}");
        assert!(
            ap_src.contains(&code),
            "core/architecture/anti_patterns.vr missing code `{code}`"
        );
    }
    assert!(
        ap_src.contains("anti_pattern_full_roster().len() == 46"),
        "anti_patterns.vr roster size invariant must be updated to 46"
    );
}

#[test]
fn proof_honesty_points_to_each_clause_and_field_with_structured_help() {
    let source = r#"@arch_module(lifecycle = Lifecycle.Definition)
@no_implicit_prelude
module test.locations;
fn vac(x: Int) -> Int
    ensures true
    ensures x == x
{ x }
public type FakeProofWitness is {
    has_universal_property: Bool,
};
theorem omitted() proof by auto;
theorem mixed(y: Int) requires y > 0 ensures y >= 0 : y == y proof by auto;
theorem strengthened(z: Int) requires z > 0 ensures z > 0 : z != 0 proof by auto;
axiom missing();
"#;
    let temp = create_temp_source(source);
    let mut session = Session::new(CompilerOptions {
        input: temp.path().to_path_buf(),
        verify_mode: VerifyMode::Runtime,
        ..Default::default()
    });
    let _ = CompilationPipeline::new(&mut session).run_check_only();
    let diagnostics = session.diagnostics();
    let mut seen = List::new();
    for diagnostic in diagnostics.iter() {
        let code = diagnostic.code().unwrap_or_default();
        if !matches!(code, "ATS-V-AP-041" | "ATS-V-AP-043") {
            continue;
        }
        assert_eq!(diagnostic.severity(), Severity::Error);
        assert!(!diagnostic.helps().is_empty());
        let span = diagnostic.primary_span().expect("originating AST site");
        let line = source.lines().nth(span.line - 1).unwrap();
        seen.push((code, &line[span.column - 1..span.end_column - 1]));
    }
    seen.sort_unstable();
    assert_eq!(seen.as_slice(), &[
        ("ATS-V-AP-041", "missing"),
        ("ATS-V-AP-041", "omitted"),
        ("ATS-V-AP-041", "true"),
        ("ATS-V-AP-041", "x == x"),
        ("ATS-V-AP-041", "y == y"),
        ("ATS-V-AP-043", "has_universal_property"),
    ]);
}
