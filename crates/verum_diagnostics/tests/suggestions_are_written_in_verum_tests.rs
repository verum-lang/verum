//! Every code snippet this crate suggests must be Verum, not Rust (T1142).
//!
//! The suggester exists to teach newcomers the difference between the two
//! languages. Until T1142 it emitted, among others:
//!
//! ```text
//!   {value}.parse::<Int>()?        turbofish; Verum has parse_int()
//!   Maybe::Some({value})           `::`; core/ writes Maybe.Some(x)
//!   <Self as Trait>::Assoc         no such form; Verum says Self.Assoc
//!   using {mod}::{sym};            `using [..]` is the CONTEXT clause,
//!                                  not an import — that is `mount a.b;`
//!   {T}::with_capacity(n)          Verum: List.with_capacity(n)
//!   -> Option<T>                   Verum has no Option; it is Maybe<T>
//!   {value}.into_array()           method and target type both fictional
//!
//! Two of those were PINNED by tests asserting the Rust spelling, so the
//! suite did not merely miss the defect — it required it. That is the
//! reason this file scans the source instead of calling the ~46 template
//! functions one by one: a per-function assertion is exactly what failed,
//! because each one only ever knew about the snippet in front of it.
//!
//! Scanning source from a test is unusual. It is the right shape here
//! because the defect class is literally "a string literal in this file
//! spells Verum wrong", and a new template added tomorrow is caught
//! without anyone remembering to extend a list.

/// The diagnostic template files that emit Verum source for users to copy.
const SUGGESTION_RS: &str = include_str!("../src/suggestion.rs");
const RECOVERY_RS: &str = include_str!("../src/recovery.rs");
const REFINEMENT_ERROR_RS: &str = include_str!("../src/refinement_error.rs");
const TRY_OPERATOR_ERRORS_RS: &str = include_str!("../src/try_operator_errors.rs");
const CAPABILITY_ERRORS_RS: &str = include_str!("../src/capability_attenuation_errors.rs");
const CONTEXT_ERROR_RS: &str = include_str!("../src/context_error.rs");
const MUST_HANDLE_ERRORS_RS: &str = include_str!("../src/must_handle_errors.rs");
const PROOF_REPAIR_RS: &str = include_str!("../src/proof_repair.rs");

/// Pull out the string literals that become user-facing Verum code.
///
/// Deliberately over-collects rather than under-collects: a literal that
/// is not really emitted code costs a false alarm someone can silence in
/// a line, while a missed one costs a user a snippet that does not parse.
fn emitted_snippets(src: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    // Stop before inline `#[cfg(test)]` modules and explicit Rust-to-Verum
    // migration lookup tables (`RUST_KEYWORD_MAP` / `RUST_TYPE_MAP` / `RUST_MACRO_MAP`).
    let prod_src = src.split("\n#[cfg(test)]").next().unwrap_or(src);
    let prod_src = prod_src
        .split("// Rust-to-Verum Migration Helpers")
        .next()
        .unwrap_or(prod_src);

    let mut in_multiline_emit = false;
    for (idx, line) in prod_src.lines().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") {
            continue;
        }
        // Collect emit sites across `.code(`, `.description(`, `.help(`,
        // `template:`, `Text::from(`, `description:`, `push_str(&format!(`,
        // and multi-line string continuations inside `.help(format!(...))`.
        let is_emit_site = line.contains(".code(")
            || line.contains(".description(")
            || line.contains(".help(")
            || line.contains("template:")
            || line.contains("Text::from(")
            || line.contains("description:")
            || line.contains("push_str(&format!(")
            || line.contains("use_safe_method(");
        let is_bare_string_arg = trimmed.starts_with('"')
            && (trimmed.contains("{}") || trimmed.ends_with('\\') || trimmed.ends_with("\","));

        if in_multiline_emit {
            out.push((lineno, trimmed.to_string()));
            if !trimmed.ends_with('\\') {
                in_multiline_emit = false;
            }
            continue;
        }

        if !(is_emit_site || is_bare_string_arg) {
            continue;
        }
        if trimmed.ends_with('\\') {
            in_multiline_emit = true;
            out.push((lineno, trimmed.to_string()));
            continue;
        }
        let mut rest = line;
        while let Some(open) = rest.find('"') {
            let after = &rest[open + 1..];
            let Some(close) = after.find('"') else { break };
            out.push((lineno, after[..close].to_string()));
            rest = &after[close + 1..];
        }
    }
    out
}

/// Spellings that belong to Rust and have a different form in Verum.
///
/// `Result` is absent on purpose: Verum has `Result<T, E>` and core/ uses
/// it throughout. Listing it would be the mirror defect — a gate that
/// rejects correct code.
const RUST_ONLY: &[(&str, &str)] = &[
    ("::", "Verum has no path separator `::` — types and modules use `.`"),
    ("Option<", "Verum's optional type is `Maybe<T>`"),
    ("Vec<", "Verum's growable sequence is `List<T>`"),
    ("Vec::", "Verum's growable sequence is `List` with `.` path separator"),
    ("HashMap", "Verum's map is `Map<K, V>`"),
    ("HashSet", "Verum's set is `Set<T>`"),
    ("Box::", "Verum allocates with `Heap.new(x)`"),
    ("Box<", "Verum's heap pointer is `Heap<T>`"),
    ("assert!", "Verum built-ins have no `!` suffix — use `assert(...)`"),
    ("assert_eq!", "Verum built-ins have no `!` suffix — use `assert_eq(...)`"),
    ("println!", "Verum built-ins have no `!` suffix — use `print(...)`"),
    ("eprintln!", "Verum built-ins have no `!` suffix — use `eprint(...)`"),
    ("format!", "Verum uses `f\"...\"` format literals instead of `format!`"),
    ("panic!", "Verum built-ins have no `!` suffix — use `panic(...)`"),
    ("vec!", "Verum uses `[...]` or `List(...)` instead of `vec!`"),
    ("matches!", "Verum uses `x is Pattern` instead of `matches!`"),
    ("#[test]", "Verum attributes use `@` prefix — use `@test`"),
    ("#[derive", "Verum attributes use `@` prefix — use `@derive(...)`"),
    ("#[repr", "Verum attributes use `@` prefix — use `@repr(...)`"),
    ("mod {};", "Verum declares modules with `module name;`, not `mod name;`"),
    ("struct ", "Verum defines record types with `type Name is { ... };`"),
    ("enum ", "Verum defines sum types with `type Name is A | B;`"),
    ("impl ", "Verum uses `implement`, not `impl`"),
];

fn check(file: &str, src: &str) -> Vec<String> {
    let mut problems = Vec::new();
    for (lineno, snippet) in emitted_snippets(src) {
        for (needle, why) in RUST_ONLY {
            if snippet.contains(*needle) {
                problems.push(format!(
                    "{file}:{lineno} emits `{snippet}` containing `{needle}` — {why}"
                ));
            }
        }
    }
    problems
}

#[test]
fn suggested_snippets_contain_no_rust_only_spelling() {
    let mut problems = Vec::new();
    for (name, src) in [
        ("src/suggestion.rs", SUGGESTION_RS),
        ("src/recovery.rs", RECOVERY_RS),
        ("src/refinement_error.rs", REFINEMENT_ERROR_RS),
        ("src/try_operator_errors.rs", TRY_OPERATOR_ERRORS_RS),
        ("src/capability_attenuation_errors.rs", CAPABILITY_ERRORS_RS),
        ("src/context_error.rs", CONTEXT_ERROR_RS),
        ("src/must_handle_errors.rs", MUST_HANDLE_ERRORS_RS),
        ("src/proof_repair.rs", PROOF_REPAIR_RS),
    ] {
        problems.extend(check(name, src));
    }

    assert!(
        problems.is_empty(),
        "suggestions must be written in Verum, not Rust:\n  {}",
        problems.join("\n  ")
    );
}

#[test]
fn the_scanner_can_actually_fail() {
    // The test above asserts an ABSENCE, which passes for free if the
    // extractor silently matches nothing. This is its positive control:
    // a source fragment that must be reported, across all emit spellings.
    let planted = r##"
        fn a() { SuggestionBuilder::new("x").code(format!("Maybe::Some({})", v)) }
        fn b() { TypeConversion { template: "{value}.to_vec()".into(), to: "Vec<T>".into() } }
        fn c() { SuggestionBuilder::new("x").code(format!("assert!({});", cond)) }
        fn d() { SuggestionBuilder::new("x").code("#[test]\nfn t() {}") }
        fn e() { SuggestionBuilder::new("x").code(format!("mod {};", m)) }
    "##;
    let problems = check("planted.rs", planted);
    assert!(
        problems.len() >= 5,
        "the scanner failed to flag deliberately bad snippets — it is \
         reporting clean because it sees nothing, not because there is \
         nothing. got: {problems:?}"
    );
}

#[test]
fn the_scanner_reads_a_real_and_non_empty_surface() {
    // Second half of the control: the real files must yield snippets at
    // all. If a refactor moves the templates elsewhere, this test fails
    // loudly rather than letting the suite report a clean scan of an
    // empty set.
    let n = emitted_snippets(SUGGESTION_RS).len() + emitted_snippets(RECOVERY_RS).len();
    assert!(
        n >= 40,
        "expected the suggestion sources to yield a substantial number of \
         emitted snippets, found {n} — the extractor is looking at the \
         wrong thing, or the templates have moved"
    );
}

#[test]
fn module_import_recovery_uses_verum_mount_not_using() {
    use verum_diagnostics::recovery::{ErrorRecovery, NameContext};

    let recovery = ErrorRecovery::new();
    let actions =
        recovery.suggest_fixes_for_undefined_name("core.collections", &[], &[], NameContext::Module);
    assert!(
        actions
            .iter()
            .any(|a| a.description.contains("mount core.collections")
                && a.code_change
                    .as_ref()
                    .is_some_and(|c| c.as_str() == "mount core.collections")),
        "expected Verum `mount` suggestion, got: {actions:?}"
    );
    assert!(
        actions
            .iter()
            .all(|a| !a.description.contains("using ")
                && !a.code_change.as_ref().is_some_and(|c| c.contains("using "))),
        "module import recovery must never suggest `using` (context clause): {actions:?}"
    );
}

#[test]
fn non_migration_explanations_use_verum_syntax_and_have_no_duplicate_keys() {
    use verum_diagnostics::{get_explanation, list_error_codes};

    const EXPLANATIONS_RS: &str = include_str!("../src/explanations.rs");
    let mut seen_keys = std::collections::BTreeSet::new();
    for line in EXPLANATIONS_RS.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("map.insert(\"") {
            if let Some(code) = rest.split('"').next() {
                assert!(
                    seen_keys.insert(code.to_string()),
                    "duplicate explanation key `{code}` in explanations.rs"
                );
            }
        } else if trimmed.starts_with("\"E") && trimmed.ends_with("\".into(),") {
            let code = trimmed
                .trim_start_matches('"')
                .trim_end_matches("\".into(),");
            assert!(
                seen_keys.insert(code.to_string()),
                "duplicate explanation key `{code}` in explanations.rs"
            );
        }
    }

    // E0E0, E0E1, E0E2 are explicitly Rust-to-Verum migration explanations.
    let migration_codes = ["E0E0", "E0E1", "E0E2"];
    for code in list_error_codes() {
        if migration_codes.contains(&code.as_str()) {
            continue;
        }
        let exp = get_explanation(&code).unwrap();
        let mut fragments: Vec<(&str, &str)> = vec![("description", exp.description.as_str())];
        for ex in &exp.examples {
            fragments.push(("example.code", ex.code.as_str()));
            if let Some(correct) = &ex.correct {
                fragments.push(("example.correct", correct.as_str()));
            }
        }
        for sol in &exp.solutions {
            fragments.push(("solution.description", sol.description.as_str()));
            if let Some(c) = &sol.code {
                fragments.push(("solution.code", c.as_str()));
            }
        }
        for (where_, text) in fragments {
            for (needle, why) in RUST_ONLY {
                assert!(
                    !text.contains(*needle),
                    "{code} {where_} contains Rust-only `{needle}` ({why}):\n{text}"
                );
            }
            for rust_macro in ["println!", "eprintln!"] {
                assert!(
                    !text.contains(rust_macro),
                    "{code} {where_} contains Rust macro `{rust_macro}`:\n{text}"
                );
            }
        }
    }
}
