//! Error code explanation command.
//!
//! Provides detailed explanations for Verum compiler error codes.
//! Usage: verum explain E0312

use crate::error::Result;
use crate::ui;
use colored::Colorize;
use verum_common::{List, Set, Text};
use verum_diagnostics::{get_explanation, list_error_codes, render_explanation, search_errors};

/// Summary of a diagnostic code merged from `verum_diagnostics` and
/// `verum_error::registry::REGISTRY`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeSummary {
    pub code: Text,
    pub category: &'static str,
    pub title: Text,
    pub has_long_form: bool,
}

const CATEGORY_ORDER: &[(&str, &str)] = &[
    ("parse", "Parse Errors"),
    ("name", "Name Resolution Errors"),
    ("module", "Module Errors"),
    ("memory", "Memory & CBGR Errors"),
    ("type", "Type System Errors"),
    ("verify", "Verification & Refinement Errors"),
    ("context", "Context System Errors"),
    ("async", "Async Errors"),
    ("ffi", "FFI Errors"),
    ("meta", "Compile-Time Meta & Quote Hygiene Errors"),
    ("lint", "Lint Diagnostics"),
    ("internal", "Internal Compiler Diagnostics"),
    ("other", "Other Diagnostics"),
];

fn category_rank(label: &str) -> usize {
    CATEGORY_ORDER
        .iter()
        .position(|(k, _)| *k == label)
        .unwrap_or(CATEGORY_ORDER.len())
}

fn category_heading(label: &str) -> &'static str {
    CATEGORY_ORDER
        .iter()
        .find(|(k, _)| *k == label)
        .map(|(_, heading)| *heading)
        .unwrap_or("Other Diagnostics")
}

fn infer_explanation_category(code: &str) -> &'static str {
    if code.starts_with('M') {
        return "meta";
    }
    if code.starts_with("E01") || code.starts_with("E3") {
        "memory"
    } else if code.starts_with("E02") || code.starts_with("E4") {
        "type"
    } else if code.starts_with("E03") {
        if matches!(code, "E0301" | "E0302" | "E0303" | "E0304" | "E0306") {
            "context"
        } else {
            "verify"
        }
    } else if code.starts_with("E05") || code.starts_with("E5") {
        "verify"
    } else if code.starts_with("E6") {
        "context"
    } else if code.starts_with("E2") {
        "module"
    } else if code.starts_with("E1") {
        "name"
    } else if code.starts_with("E0") {
        "parse"
    } else {
        "other"
    }
}

fn build_code_summary(code: &str) -> CodeSummary {
    let explanation = get_explanation(code);
    let reg_entry = verum_error::registry::lookup(code);
    let category = reg_entry
        .map(|entry| entry.category.label())
        .unwrap_or_else(|| infer_explanation_category(code));
    let title = explanation
        .map(|exp| exp.title.clone())
        .or_else(|| reg_entry.map(|entry| Text::from(entry.description)))
        .unwrap_or_default();
    CodeSummary {
        code: Text::from(code),
        category,
        title,
        has_long_form: explanation.is_some(),
    }
}

/// Normalize a user-supplied diagnostic code, handling `'E'` (error), `'W'`
/// (warning), and `'M'` (compile-time meta / quote hygiene) prefixes as well
/// as bare numeric codes like `"0312"` or `"400"`.
pub fn normalize_code(code: &str) -> Text {
    let trimmed = code.trim();
    let first = trimmed.chars().next().map(|c| c.to_ascii_uppercase());
    if matches!(first, Some('E') | Some('W') | Some('M')) {
        Text::from(trimmed.to_ascii_uppercase())
    } else {
        Text::from(format!("E{}", trimmed.to_ascii_uppercase()))
    }
}

/// Collect every known diagnostic code from BOTH `verum_diagnostics` and
/// `verum_error::registry::REGISTRY`, deduplicated and grouped by category.
pub fn collect_all_codes() -> List<CodeSummary> {
    let mut seen: Set<Text> = Set::new();
    let mut summaries: List<CodeSummary> = List::new();

    for code in list_error_codes() {
        if seen.insert(code.clone()) {
            summaries.push(build_code_summary(code.as_str()));
        }
    }
    for registered in verum_error::registry::REGISTRY.keys() {
        let code = Text::from(*registered);
        if seen.insert(code) {
            summaries.push(build_code_summary(registered));
        }
    }

    summaries.sort_by(|a, b| {
        category_rank(a.category)
            .cmp(&category_rank(b.category))
            .then_with(|| a.code.as_str().cmp(b.code.as_str()))
    });
    summaries
}

/// Search BOTH `verum_diagnostics` explanations AND `verum_error::registry::REGISTRY`
/// (matching code, description/title, and category label, case-insensitively).
pub fn collect_search_matches(keyword: &str) -> List<CodeSummary> {
    let keyword_lower = keyword.trim().to_lowercase();
    if keyword_lower.is_empty() {
        return List::new();
    }

    let mut matched: Set<Text> = Set::new();

    for code in search_errors(&keyword_lower) {
        matched.insert(code);
    }
    for code in list_error_codes() {
        if code.as_str().to_lowercase().contains(&keyword_lower) {
            matched.insert(code);
        }
    }
    for entry in verum_error::registry::REGISTRY.values() {
        if entry.code.to_lowercase().contains(&keyword_lower)
            || entry.description.to_lowercase().contains(&keyword_lower)
            || entry.category.label().to_lowercase().contains(&keyword_lower)
        {
            matched.insert(Text::from(entry.code));
        }
    }

    let mut summaries: List<CodeSummary> = matched
        .iter()
        .map(|code| build_code_summary(code.as_str()))
        .collect();

    summaries.sort_by(|a, b| {
        let a_exact = a.code.as_str().eq_ignore_ascii_case(&keyword_lower);
        let b_exact = b.code.as_str().eq_ignore_ascii_case(&keyword_lower);
        b_exact
            .cmp(&a_exact)
            .then_with(|| category_rank(a.category).cmp(&category_rank(b.category)))
            .then_with(|| a.code.as_str().cmp(b.code.as_str()))
    });
    summaries
}

/// Execute the explain command
pub fn execute(code: &str, no_color: bool) -> Result<()> {
    // Normalize the code, handling it with or without its prefix letter.
    //
    // `W` (warnings) and `M` (compile-time meta / quote hygiene) belong here
    // alongside `E` (errors). Without `W` and `M`, bare-number fallback turns
    // `"W0319"` into `"EW0319"` and `"M402"` into `"EM402"`, codes no table
    // can hold. Every diagnostic code the compiler emits must be lookupable.
    let normalized_code = normalize_code(code);

    // Try to get the explanation
    if let Some(explanation) = get_explanation(normalized_code.as_str()) {
        let rendered = render_explanation(explanation, !no_color);
        println!("{}", rendered);
        Ok(())
    } else if let Some(entry) = verum_error::registry::lookup(normalized_code.as_str()) {
        // The explanation TABLE and the codes the compiler actually PRINTS
        // were, until this fallback existed, disjoint sets. The table holds
        // long-form explanations for select codes; the compiler emits hundreds
        // more registered in `verum_error::registry::REGISTRY` (including
        // three-digit `E*`, warning `W*`, and meta `M*` codes). A one-line
        // description is less than a hand-written explanation, but it is what
        // the compiler can honestly say about every code it can produce, and
        // it cannot drift: the same table the diagnostic was checked against
        // answers here.
        println!("{}", normalized_code.as_str().bold());
        println!();
        println!("  {}", entry.description);
        println!();
        println!(
            "  {} {}",
            "category:".bright_black(),
            entry.category.label()
        );
        println!();
        println!(
            "{}",
            "This code has no long-form explanation yet — the line above is its\n\
             registry entry. `verum explain` shows a worked example, causes and\n\
             fixes for codes that have one."
                .bright_black()
        );
        Ok(())
    } else {
        // Error code not found - show helpful message
        eprintln!(
            "{} Error code '{}' not found",
            "Error:".red().bold(),
            normalized_code
        );
        eprintln!();

        // Try to search for similar codes across BOTH tables
        let search_results = collect_search_matches(code);
        if !search_results.is_empty() {
            eprintln!("{}", "Did you mean one of these?".yellow());
            for result in search_results.iter().take(5) {
                eprintln!("  • {} - {}", result.code.as_str().green(), result.title);
            }
            eprintln!();
        }

        // Show available codes — from BOTH tables, grouped by category.
        eprintln!("{}", "Available error codes:".cyan());
        let codes = collect_all_codes();

        let mut current_category = "";
        for entry in codes {
            if entry.category != current_category {
                if !current_category.is_empty() {
                    eprintln!();
                }
                current_category = entry.category;
                eprintln!(
                    "  {} [{}]",
                    category_heading(current_category).bold(),
                    current_category
                );
            }

            eprintln!("    {}", entry.code.as_str().green());
        }

        eprintln!();
        let usage_msg: &str = "Usage: verum explain E400";
        eprintln!("{}", usage_msg.bright_black());

        // Return the failure rather than calling `std::process::exit(1)`
        // here. `main` already maps an Err to a non-zero exit
        // (`process::exit(e.exit_code())`), so the exit behaviour is
        // unchanged — while keeping this branch directly unit-testable.
        Err(crate::error::CliError::Custom(format!(
            "unknown error code '{normalized_code}'"
        )))
    }
}

/// List all error codes with brief descriptions (merging both `verum_diagnostics`
/// and `verum_error::registry::REGISTRY`).
pub fn list_all() -> Result<()> {
    ui::info("Available Verum Error Codes");
    println!();

    let codes = collect_all_codes();
    let mut current_category = "";

    for entry in codes {
        if entry.category != current_category {
            if !current_category.is_empty() {
                println!();
            }
            current_category = entry.category;

            let heading = format!(
                "{} [{}]",
                category_heading(current_category),
                current_category
            );
            println!("{}", heading.bold().cyan());
            println!("{}", "─".repeat(50).cyan());
        }

        println!(
            "  {} - {}",
            entry.code.as_str().green().bold(),
            entry.title
        );
    }

    println!();
    let info_msg: &str = "Use 'verum explain <CODE>' for detailed information";
    println!("{}", info_msg.bright_black());

    Ok(())
}

/// Search for error codes by keyword across both `verum_diagnostics` and
/// `verum_error::registry::REGISTRY`.
pub fn search(keyword: &str) -> Result<()> {
    let results = collect_search_matches(keyword);

    if results.is_empty() {
        eprintln!(
            "{} No error codes found matching '{}'",
            "Info:".yellow(),
            keyword
        );
        eprintln!();
        let try_msg: &str = "Try searching for:";
        eprintln!("{}", try_msg.bright_black());
        eprintln!("  • refinement");
        eprintln!("  • context");
        eprintln!("  • quote");
        eprintln!("  • overflow");
        eprintln!("  • division");
        return Ok(());
    }

    ui::info(&format!("Error codes matching '{}':", keyword));
    println!();

    for entry in results {
        println!(
            "  {} [{}] - {}",
            entry.code.as_str().green().bold(),
            entry.category.bright_black(),
            entry.title
        );
    }

    println!();
    let info_msg: &str = "Use 'verum explain <CODE>' for detailed information";
    println!("{}", info_msg.bright_black());

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_execute_with_valid_code() {
        let result = execute("E0312", true);
        assert!(result.is_ok());
    }

    #[test]
    fn test_execute_with_code_without_e() {
        let result = execute("0312", true);
        assert!(result.is_ok());
    }

    #[test]
    fn test_list_all() {
        let result = list_all();
        assert!(result.is_ok());
    }

    #[test]
    fn test_search_refinement() {
        let result = search("refinement");
        assert!(result.is_ok());
    }

    /// The codes a user actually sees must be explainable.
    #[test]
    fn codes_the_compiler_actually_prints_are_explainable() {
        for code in ["E100", "E400", "E404", "E102", "E305", "E600"] {
            assert!(
                execute(code, true).is_ok(),
                "`verum explain {code}` failed, but the compiler can print {code}"
            );
        }
    }

    /// Warnings and four-digit codes must also be explainable.
    #[test]
    fn warnings_and_four_digit_codes_are_explainable_too() {
        for code in ["E0319", "E0601", "E0000", "E430"] {
            assert!(
                execute(code, true).is_ok(),
                "`verum explain {code}` failed, but the compiler prints {code}"
            );
        }
        for code in ["W0319", "W0500", "W0601", "W1003", "W502", "W001"] {
            assert!(
                execute(code, true).is_ok(),
                "`verum explain {code}` failed — a warning a user was just \
                 shown must be lookupable"
            );
        }
    }

    /// Compile-time meta and quote-hygiene (`M*`) codes must normalize without
    /// prepending `E` and resolve through the registry.
    #[test]
    fn meta_codes_are_normalized_and_explainable() {
        assert_eq!(normalize_code("M400").as_str(), "M400");
        assert_eq!(normalize_code("m402").as_str(), "M402");
        assert_eq!(normalize_code("  m001  ").as_str(), "M001");
        assert_eq!(normalize_code("400").as_str(), "E400");
        assert_eq!(normalize_code("w0319").as_str(), "W0319");

        for code in [
            "M000", "M001", "M101", "M201", "M301", "M400", "M402", "M408", "M501", "M601",
            "m400", "m402",
        ] {
            assert!(
                execute(code, true).is_ok(),
                "`verum explain {code}` failed, but {code} is registered in REGISTRY"
            );
        }
        assert!(execute("M999", true).is_err(), "M999 is not registered");
    }

    /// Lower case reaches the same entry, for E, W, and M prefixes.
    #[test]
    fn the_letter_is_case_insensitive_for_warnings_as_well_as_errors() {
        assert!(execute("e400", true).is_ok());
        assert!(execute("w0319", true).is_ok());
        assert!(execute("m402", true).is_ok());
    }

    /// `list_all` / `collect_all_codes` must merge BOTH `list_error_codes()`
    /// AND `verum_error::registry::REGISTRY` without omitting registry codes or
    /// producing duplicates.
    #[test]
    fn list_all_merges_explanations_and_registry_without_duplicates() {
        let all = collect_all_codes();
        let mut seen: Set<Text> = Set::new();
        for item in &all {
            assert!(
                seen.insert(item.code.clone()),
                "duplicate code {} in collect_all_codes()",
                item.code
            );
            assert!(
                !item.title.is_empty(),
                "code {} has an empty title/description",
                item.code
            );
        }

        // Every hand-written explanation code is present.
        for code in list_error_codes() {
            assert!(
                seen.contains(&code),
                "explanation code {code} missing from collect_all_codes()"
            );
        }

        // Every registry code is present (including E400, E408, W0319, M400, M402).
        for registered in verum_error::registry::REGISTRY.keys() {
            let key = Text::from(*registered);
            assert!(
                seen.contains(&key),
                "registry code {registered} missing from collect_all_codes()"
            );
        }
        assert!(all.len() >= verum_error::registry::count());
        assert!(seen.contains(&Text::from("E400")));
        assert!(seen.contains(&Text::from("E408")));
        assert!(seen.contains(&Text::from("W0319")));
        assert!(seen.contains(&Text::from("M400")));
        assert!(seen.contains(&Text::from("M402")));
    }

    /// `search` / `collect_search_matches` must search BOTH `search_errors`
    /// AND `verum_error::registry::REGISTRY` (code, description, category).
    #[test]
    fn search_matches_registry_codes_descriptions_and_categories() {
        let e400_hits = collect_search_matches("E400");
        assert!(
            e400_hits.iter().any(|c| c.code.as_str() == "E400"),
            "search(\"E400\") must find E400"
        );
        assert_eq!(
            e400_hits[0].code.as_str(),
            "E400",
            "exact code match should sort first"
        );

        let mismatch_hits = collect_search_matches("type mismatch");
        assert!(
            mismatch_hits.iter().any(|c| c.code.as_str() == "E400"),
            "search(\"type mismatch\") must find E400"
        );

        let reg_only_hits = collect_search_matches("dependent value-argument");
        assert!(
            reg_only_hits.iter().any(|c| c.code.as_str() == "E408"),
            "search(\"dependent value-argument\") must find registry-only code E408"
        );

        let quote_hits = collect_search_matches("hygiene");
        assert!(
            quote_hits.iter().any(|c| c.code.as_str() == "M402"),
            "search(\"hygiene\") must find M402"
        );

        let meta_cat_hits = collect_search_matches("meta");
        assert!(
            meta_cat_hits.iter().any(|c| c.code.as_str() == "M400"),
            "search(\"meta\") must match category label `meta`"
        );

        let none = collect_search_matches("zzz_definitely_not_a_real_code_xyz");
        assert!(none.is_empty());

        assert!(search("E400").is_ok());
        assert!(search("hygiene").is_ok());
    }

    /// And a code that exists in NEITHER table is still an error — the
    /// fallback must not turn every string into a plausible answer.
    #[test]
    fn a_code_in_no_table_is_reported_as_unknown() {
        assert!(
            execute("E999", true).is_err(),
            "E999 is in neither table; reporting it as explainable would make \
             the command useless as a check"
        );
        assert!(execute("E12345", true).is_err(), "not a well-formed code");
    }
}
