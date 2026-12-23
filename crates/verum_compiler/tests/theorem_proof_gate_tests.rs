#![cfg(test)]

//! PROOF-TACTIC-ACCEPT-1 (T0105) regression gate.
//!
//! A `theorem` / `lemma` / `corollary` with a written proof body is a
//! hard claim: if the proof does not discharge, compilation MUST fail
//! (E0319), and if the proof is admitted (`admit` / `sorry` anywhere
//! in the body), compilation MUST warn (W0319) on every build. Before
//! this gate the pipeline logged a `tracing::warn` (invisible at
//! default log levels) and returned `Ok(())` — a false theorem with a
//! nonsense proof compiled silently.
//!
//! Related code:
//! - `crates/verum_compiler/src/pipeline/theorem_proofs.rs` — the
//!  diagnostic gate (E0319 / W0319).
//! - `crates/verum_ast/src/decl.rs` — `ProofBody::contains_unsafe`
//!  (recursive admit/sorry detection, the AST-level authority).
//! - `crates/verum_compiler/src/phases/proof_verification.rs` — the
//!  SMT-backed proof discharge engine.

use std::io::Write;
use std::path::PathBuf;
use tempfile::NamedTempFile;
use verum_compiler::{CompilationPipeline, CompilerOptions, Session, VerifyMode};

// =============================================================================
// Helpers
// =============================================================================

/// Create a temp `.vr` file containing the given source and return it.
fn create_temp_source(source: &str) -> NamedTempFile {
    let mut file = NamedTempFile::new().expect("temp file");
    write!(file, "{}", source).expect("write temp file");
    file
}

/// Options with SMT proof verification ON (the theorem-proof gate runs
/// only when `verify_mode.use_smt()`).
fn opts_for(temp: &NamedTempFile) -> CompilerOptions {
    CompilerOptions {
        input: temp.path().to_path_buf(),
        output: PathBuf::from("/tmp/theorem_proof_gate_test.out"),
        verify_mode: VerifyMode::Proof,
        ..Default::default()
    }
}

/// Outcome of a check-only run: (pipeline_ok, error codes, warning codes).
fn check(source: &str) -> (bool, Vec<String>, Vec<String>) {
    check_module(&format!(
        "@no_implicit_prelude module test.proof_gate;\n{source}"
    ))
}

fn check_module(source: &str) -> (bool, Vec<String>, Vec<String>) {
    let temp = create_temp_source(source);
    let opts = opts_for(&temp);
    let mut session = Session::new(opts);
    let mut pipeline = CompilationPipeline::new(&mut session);
    let ok = pipeline.run_check_only().is_ok() && !session.has_errors();

    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    for d in session.diagnostics().iter() {
        let code = d.code().unwrap_or("").to_string();
        match d.severity() {
            verum_diagnostics::Severity::Error => errors.push(code),
            verum_diagnostics::Severity::Warning => warnings.push(code),
            _ => {}
        }
    }
    (ok, errors, warnings)
}

// =============================================================================
// The gate
// =============================================================================

/// A FALSE proposition with a real (non-admitting) proof must fail
/// compilation with E0319 — this exact shape compiled silently before
/// the gate landed.
#[test]
fn false_theorem_with_real_tactic_fails_compilation() {
    let source = r#"
        theorem impossible()
            ensures 1 == 2
            proof by trivial;

        fn main() { }
    "#;
    let (ok, errors, _warnings) = check(source);
    assert!(
        !ok,
        "a theorem whose proof cannot discharge MUST fail compilation"
    );
    assert!(
        errors.iter().any(|c| c == "E0319"),
        "expected E0319 proof-verification error, got errors: {:?}",
        errors
    );
}

/// `proof by auto` on a false proposition must fail the same way —
/// the automated tactic must not fabricate a discharge.
#[test]
fn false_theorem_with_auto_fails_compilation() {
    let source = r#"
        theorem also_impossible(n: Int)
            requires n > 0
            ensures n < 0
            proof by auto;

        fn main() { }
    "#;
    let (ok, errors, _warnings) = check(source);
    assert!(!ok, "auto on an unsatisfiable goal MUST fail compilation");
    assert!(
        errors.iter().any(|c| c == "E0319"),
        "expected E0319, got errors: {:?}",
        errors
    );
}

/// An admitted proof compiles — that is the sanctioned development
/// escape hatch — but MUST carry the W0319 unverified-proposition
/// warning.
#[test]
fn admitted_theorem_compiles_with_unverified_warning() {
    let source = r#"
        theorem admitted_claim()
            ensures 1 == 2
            proof by admit;

        fn main() { }
    "#;
    let (ok, errors, warnings) = check(source);
    assert!(
        ok,
        "an admitted proof is the explicit escape hatch and must compile; errors: {:?}",
        errors
    );
    assert!(
        warnings.iter().any(|c| c == "W0319"),
        "expected W0319 admitted-proof warning, got warnings: {:?}",
        warnings
    );
}

/// `sorry` behaves exactly like `admit`.
#[test]
fn sorry_theorem_compiles_with_unverified_warning() {
    let source = r#"
        theorem sorried_claim()
            ensures 2 == 3
            proof by sorry;

        fn main() { }
    "#;
    let (ok, _errors, warnings) = check(source);
    assert!(ok, "a sorry proof must compile");
    assert!(
        warnings.iter().any(|c| c == "W0319"),
        "expected W0319 for sorry, got warnings: {:?}",
        warnings
    );
}

/// An admit nested inside a combinator is still an admitted proof —
/// the detection is a recursive AST walk, not a top-level match (the
/// pre-gate detector string-matched a Debug render and never fired).
#[test]
fn admit_nested_in_combinator_still_flags_unverified() {
    let source = r#"
        theorem nested_admit()
            ensures 1 == 2
            proof by first [ admit, trivial ];

        fn main() { }
    "#;
    let (ok, errors, warnings) = check(source);
    // Whether the alternative closes the goal or not, the admitted
    // escape hatch in the source must surface: either the proof is
    // accepted-with-W0319 or rejected outright with E0319. Silence is
    // the only forbidden outcome.
    assert!(
        warnings.iter().any(|c| c == "W0319") || (!ok && errors.iter().any(|c| c == "E0319")),
        "nested admit must not pass silently (ok={}, errors={:?}, warnings={:?})",
        ok,
        errors,
        warnings
    );
}

/// Control: a TRUE proposition with a working proof compiles with no
/// proof diagnostics at all.
#[test]
fn true_theorem_verifies_without_diagnostics() {
    let source = r#"
        theorem arithmetic_holds()
            ensures 1 + 1 == 2
            proof by auto;

        fn main() { }
    "#;
    let (ok, errors, warnings) = check(source);
    assert!(
        ok,
        "a true, proven theorem must compile; errors: {:?}",
        errors
    );
    assert!(
        !errors.iter().any(|c| c == "E0319"),
        "no E0319 expected: {:?}",
        errors
    );
    assert!(
        !warnings.iter().any(|c| c == "W0319"),
        "no W0319 expected: {:?}",
        warnings
    );
}

/// Control: an axiom (no proof body) is accepted without proof
/// diagnostics — assuming is not proving, and the axiom form is the
/// honest way to assume.
#[test]
fn axiom_accepted_without_proof_diagnostics() {
    let source = r#"
        axiom assumed_ordering(a: Int, b: Int)
            requires a < b
            ensures a <= b;

        fn main() { }
    "#;
    let (ok, errors, warnings) = check(source);
    assert!(ok, "axiom must compile; errors: {:?}", errors);
    assert!(
        !errors.iter().any(|c| c == "E0319") && !warnings.iter().any(|c| c == "W0319"),
        "axioms carry no proof-gate diagnostics (errors={:?}, warnings={:?})",
        errors,
        warnings
    );
}

/// A failed lemma is gated exactly like a failed theorem.
#[test]
fn false_lemma_fails_compilation() {
    let source = r#"
        lemma bogus_helper(x: Int)
            ensures x * 0 == 1
            proof by auto;

        fn main() { }
    "#;
    let (ok, errors, _warnings) = check(source);
    assert!(!ok, "a lemma whose proof cannot discharge MUST fail");
    assert!(
        errors.iter().any(|c| c == "E0319"),
        "expected E0319 for lemma, got: {:?}",
        errors
    );
}

/// Finite KT ratios are compared by exact cross multiplication, never by
/// integer division or rounded floating point. Their identification with the
/// predictor is separately proved by VerumExternalReplay.KTMerge in Lean.
#[test]
fn finite_kt_comparisons_discharge_and_reversed_comparisons_fail() {
    for (truth, falsehood) in [
        (
            "0 < 62142696120150 && 315208830571481 > 3 * 62142696120150",
            "0 < 62142696120150 && 315208830571481 <= 3 * 62142696120150",
        ),
        (
            "0 < 601080390 && 1 < 601080390",
            "0 < 601080390 && 1 >= 601080390",
        ),
    ] {
        let source = format!("theorem finite_claim() : {truth} proof by omega;");
        let (ok, errors, warnings) = check(&source);
        assert!(
            ok && errors.is_empty() && warnings.is_empty(),
            "{errors:?} {warnings:?}"
        );
        let source = format!("theorem finite_claim() : {falsehood} proof by omega;");
        let (ok, errors, warnings) = check(&source);
        assert!(!ok, "false finite comparison was accepted");
        assert_eq!(errors, ["E0319"], "must reach the actual proof gate");
        assert!(warnings.is_empty(), "{warnings:?}");
    }
}

#[test]
fn external_closed_theorem_module() {
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/closed_arithmetic.vr");
    verify_closed_module(&fixture);
    if let Some(path) = std::env::var_os("VERUM_CLOSED_THEOREM_MODULE") {
        verify_closed_module(std::path::Path::new(&path));
    }
}

#[test]
fn closed_module_rejects_a_false_postcondition_before_a_valid_conclusion() {
    let source = include_str!("fixtures/closed_arithmetic.vr");
    let mutated = source.replace("}) <= x", "}) < x");
    assert_ne!(source, mutated);
    let (ok, errors, warnings) = check_module(&mutated);
    assert!(!ok);
    assert_eq!(errors, ["E0319"]);
    assert!(warnings.is_empty(), "{warnings:?}");
}

#[test]
fn strict_order_disjunction_can_fail_at_equality_and_reaches_the_prover() {
    // Keep the conclusion independently provable. A reflexive conclusion
    // stops at the honesty gate before the prover checks the disjunction.
    let partition = |condition: &str| {
        check(&format!(
            "theorem partition(x: Int, y: Int) requires y > 0 ensures {condition} : y >= 0 proof by auto;"
        ))
    };
    let (ok, errors, warnings) = partition("y != 0");
    assert!(ok && errors.is_empty() && warnings.is_empty(), "{errors:?} {warnings:?}");
    for condition in ["x < 0 || x > 0", "x < 0 || 0 < x", "x == 0 || x > 0"] {
        let (ok, errors, warnings) = partition(condition);
        assert!(!ok);
        assert_eq!(errors, ["E0319"], "{condition}");
        assert!(warnings.is_empty(), "{warnings:?}");
    }
}

#[test]
fn a_vacuous_conclusion_is_rejected_before_the_partition_proof() {
    let (ok, errors, warnings) = check(
        "theorem partition(x: Int) ensures x < 0 || x > 0 : x == x proof by auto;",
    );
    assert!(!ok);
    assert_eq!(errors, ["E500"]);
    assert!(warnings.is_empty(), "{warnings:?}");
}

/// Discharge each theorem without sibling assumptions, then submit the whole
/// source to the compiler with its original imports and attributes.
fn verify_closed_module(path: &std::path::Path) {
    use verum_ast::ItemKind;
    use verum_common::span::FileId;
    use verum_compiler::phases::proof_verification::{
        ProofEvidence, ProofVerificationResult, verify_proof_body_with_aliases_and_graph,
    };
    use verum_fast_parser::FastParser;
    use verum_smt::{Context, proof_search::ProofSearchEngine};

    let source = std::fs::read_to_string(path).expect("read actual external module");
    let module = FastParser::new()
        .parse_module_str(&source, FileId::new(0))
        .expect("external module parses");
    let mut count = 0;
    for item in &module.items {
        assert!(
            !matches!(item.kind, ItemKind::Axiom(_)),
            "module contains an axiom"
        );
        let Some(theorem) = item.kind.as_theorem_decl() else {
            continue;
        };
        let result = verify_proof_body_with_aliases_and_graph(
            &mut ProofSearchEngine::new(),
            &Context::new(),
            theorem,
            &Default::default(),
            None,
            Some(&module),
        );
        let ProofVerificationResult::Verified(summary) = result else {
            panic!("{result:?}")
        };
        assert_eq!(summary.evidence, ProofEvidence::TacticDischarge);
        assert!(!summary.has_incomplete_steps());
        assert!(
            summary.goal.hypotheses.is_empty(),
            "closed claim has premises"
        );
        count += 1;
    }
    assert!(count > 0, "module contains no checked theorems");
    let (ok, errors, warnings) = check_module(&source);
    assert!(
        ok && errors.is_empty() && warnings.is_empty(),
        "{errors:?} {warnings:?}"
    );
    assert_eq!(
        std::fs::read_to_string(path).unwrap(),
        source,
        "source changed during verification"
    );
    eprintln!(
        "Verified {count} closed theorem bodies from {path:?}; tactic metadata is not a kernel certificate."
    );
}

#[test]
fn cached_theorem_is_rechecked_when_a_helper_changes_at_the_same_span() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("cache_boundary.vr");
    let cache = dir.path().join("closures");
    let check = |increment: u8| {
        let source = format!(
            "@no_implicit_prelude module test.cache_boundary;
             pure fn step(n:Int)->Int {{ n + {increment} }}
             theorem monotone(n:Int): step(n) >= n proof by omega;"
        );
        std::fs::write(&input, source).unwrap();
        let mut session = Session::new(CompilerOptions {
            input: input.clone(),
            verify_mode: VerifyMode::Proof,
            closure_cache_enabled: true,
            closure_cache_root: Some(cache.clone()),
            ..Default::default()
        });
        let result = CompilationPipeline::new(&mut session).run_check_only();
        let messages: Vec<_> = session
            .diagnostics()
            .iter()
            .map(|d| d.message().to_string())
            .collect();
        (result.is_ok() && !session.has_errors(), messages)
    };
    let first = check(0);
    assert!(first.0, "{first:?}");
    assert!(cache.read_dir().unwrap().next().is_some());
    let same = check(0);
    assert!(same.0, "{same:?}");
    let changed = check(1);
    assert!(!changed.0, "{changed:?}");
    assert!(
        changed.1.join(" ").contains("counterexample"),
        "{changed:?}"
    );
}

#[test]
fn compilation_checks_sibling_proof_dependencies_on_cold_and_cached_runs() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("siblings.vr");
    let cache = dir.path().join("closures");
    let run = |decls: &str| {
        std::fs::write(
            &input,
            format!("@no_implicit_prelude module test.siblings;\n{decls}"),
        )
        .unwrap();
        let mut session = Session::new(CompilerOptions {
            input: input.clone(),
            verify_mode: VerifyMode::Proof,
            closure_cache_enabled: true,
            closure_cache_root: Some(cache.clone()),
            ..Default::default()
        });
        let compiled = CompilationPipeline::new(&mut session)
            .run_check_only()
            .is_ok();
        let failures = session
            .diagnostics()
            .iter()
            .filter(|d| d.code() == Some("E0319"))
            .count();
        (compiled && !session.has_errors(), failures)
    };
    for (source, failures) in [
        ("theorem circle(): false proof by apply circle;", 1),
        (
            "theorem left(): false proof by apply right; theorem right(): false proof by apply left;",
            2,
        ),
        (
            "theorem use_admitted(): false proof by apply unfinished; theorem unfinished(): false proof by admit;",
            1,
        ),
        (
            "theorem consumer(b:Bool): b proof by apply guarded(b); theorem guarded(b:Bool) requires b : b proof by assumption;",
            1,
        ),
        (
            "theorem consumer(b:Bool) requires b : b proof by apply guarded(b); theorem guarded(b:Bool) requires b : b proof by assumption;",
            0,
        ),
    ] {
        for _ in 0..2 {
            assert_eq!(run(source), (failures == 0, failures), "{source}");
        }
    }
}
