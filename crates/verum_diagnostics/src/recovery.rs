//! Compiler error recovery with intelligent suggestions.
//!
//! This module implements advanced error recovery strategies for the Verum compiler,
//! enabling partial compilation and intelligent fix suggestions for IDE support.
//!
//! # Features
//!
//! - **Type error recovery**: Continue type checking with placeholder types
//! - **Name resolution recovery**: Suggest similar names on lookup failure
//! - **Partial compilation**: Generate partial IR for incremental compilation
//! - **Fix suggestions**: Multiple ranked suggestions with confidence scores
//! - **Context-aware recovery**: Different strategies based on compilation phase
//! - **Syntax error recovery**: Smart insertion/deletion for common syntax errors
//! - **Semantic error recovery**: Type coercion and implicit conversion suggestions
//!
//! # Example
//!
//! ```rust
//! use verum_diagnostics::recovery::{ErrorRecovery, RecoveryAction};
//!
//! let recovery = ErrorRecovery::new();
//! let actions = recovery.suggest_fixes_for_type_mismatch(
//!  "Int",
//!  "Text",
//!  "assignment"
//! );
//!
//! for action in actions {
//!  println!("Suggestion: {}", action.description);
//!  println!("Confidence: {}%", action.confidence);
//! }
//! ```

#[allow(unused_imports)]
use crate::{Applicability, CodeSnippet, Diagnostic, Suggestion, SuggestionBuilder};
use verum_common::{List, Maybe, Text};

/// Error recovery coordinator for the compiler.
///
/// Provides intelligent recovery strategies for various compiler errors,
/// enabling continued compilation and useful error messages even in the
/// presence of errors.
#[derive(Debug, Clone)]
pub struct ErrorRecovery {
    /// Maximum Levenshtein distance for name suggestions
    max_edit_distance: usize,
    /// Minimum confidence score for suggestions (0-100)
    min_confidence: u8,
    /// Enable experimental recovery strategies
    experimental: bool,
    /// Known type conversions for suggesting fixes
    type_conversions: List<TypeConversion>,
    /// Common syntax patterns for recovery
    syntax_patterns: List<SyntaxPattern>,
}

/// A known type conversion that can be suggested
#[derive(Debug, Clone)]
pub struct TypeConversion {
    /// Source type
    pub from: Text,
    /// Target type
    pub to: Text,
    /// Code template for the conversion
    pub template: Text,
    /// Human-readable description
    pub description: Text,
    /// Confidence level (0-100)
    pub confidence: u8,
    /// Whether this conversion is infallible
    pub infallible: bool,
}

/// A common syntax pattern for recovery
#[derive(Debug, Clone)]
pub struct SyntaxPattern {
    /// Description of the pattern
    pub description: Text,
    /// Missing element that would fix the error
    pub fix: Text,
    /// Confidence level (0-100)
    pub confidence: u8,
}

impl ErrorRecovery {
    /// Create a new error recovery coordinator with default settings.
    pub fn new() -> Self {
        Self {
            max_edit_distance: 3,
            min_confidence: 30,
            experimental: false,
            type_conversions: Self::default_type_conversions(),
            syntax_patterns: Self::default_syntax_patterns(),
        }
    }

    /// Create a recovery coordinator with custom settings.
    pub fn with_config(max_edit_distance: usize, min_confidence: u8, experimental: bool) -> Self {
        Self {
            max_edit_distance,
            min_confidence,
            experimental,
            type_conversions: Self::default_type_conversions(),
            syntax_patterns: Self::default_syntax_patterns(),
        }
    }

    /// Build default type conversions for common Verum types
    fn default_type_conversions() -> List<TypeConversion> {
        vec![
            // Numeric conversions
            TypeConversion {
                from: "Int".into(),
                to: "Text".into(),
                template: "{value}.to_string()".into(),
                description: "Convert integer to text".into(),
                confidence: 90,
                infallible: true,
            },
            TypeConversion {
                from: "Text".into(),
                to: "Int".into(),
                // Verum names the parse per target type — `parse_int`,
                // `parse_float`, `parse_bool` (core/text/text.vr:1850,
                // 2114, 2159). There is no turbofish; `::` is not Verum
                // syntax. (T1142)
                template: "{value}.parse_int()?".into(),
                description: "Parse text as integer".into(),
                confidence: 85,
                infallible: false,
            },
            TypeConversion {
                from: "Int".into(),
                to: "Float".into(),
                template: "{value} as Float".into(),
                description: "Convert integer to float".into(),
                confidence: 95,
                infallible: true,
            },
            TypeConversion {
                from: "Float".into(),
                to: "Int".into(),
                template: "{value} as Int".into(),
                description: "Truncate float to integer".into(),
                confidence: 75,
                infallible: true,
            },
            TypeConversion {
                from: "Float".into(),
                to: "Int".into(),
                template: "{value}.round() as Int".into(),
                description: "Round float to nearest integer".into(),
                confidence: 80,
                infallible: true,
            },
            // Bool conversions
            TypeConversion {
                from: "Bool".into(),
                to: "Int".into(),
                template: "if {value} {{ 1 }} else {{ 0 }}".into(),
                description: "Convert bool to integer (1 or 0)".into(),
                confidence: 90,
                infallible: true,
            },
            TypeConversion {
                from: "Int".into(),
                to: "Bool".into(),
                template: "{value} != 0".into(),
                description: "Convert integer to bool (non-zero = true)".into(),
                confidence: 85,
                infallible: true,
            },
            // Char conversions
            TypeConversion {
                from: "Char".into(),
                to: "Text".into(),
                template: "{value}.to_string()".into(),
                description: "Convert char to text".into(),
                confidence: 95,
                infallible: true,
            },
            TypeConversion {
                from: "Text".into(),
                to: "Char".into(),
                template: "{value}.chars().next()?".into(),
                description: "Get first char from text".into(),
                confidence: 70,
                infallible: false,
            },
            // Slice/List conversions.
            //
            // There is no `Array<T>` in Verum: grammar/verum.ebnf:1577
            // spells a fixed-size array `[T; N]`, and `Array<` appears
            // nowhere in core/. The entry that used to sit here offered
            // `List<T> -> Array<T>` via `into_array()` — a method that
            // exists nowhere either — and has been removed rather than
            // renamed, because core/ has no List-to-fixed-array
            // conversion to point at. `to_array` exists only on a SIMD
            // vector (core/simd/mod.vr:248), which is a different
            // operation.
            //
            // The reverse IS real, on a SLICE: core/collections/slice.vr
            // declares `implement<T> [T] { fn to_list() }`. (T1142)
            TypeConversion {
                from: "[T]".into(),
                to: "List<T>".into(),
                template: "{value}.to_list()".into(),
                description: "Collect slice into a list".into(),
                confidence: 95,
                infallible: true,
            },
            // Option/Maybe conversions
            TypeConversion {
                from: "T".into(),
                to: "Maybe<T>".into(),
                // `Maybe.Some(x)` with a DOT — core/ writes it that way
                // throughout (core/diagnostics.vr:206 and on). `::` is
                // not Verum syntax at all. (T1142)
                template: "Maybe.Some({value})".into(),
                description: "Wrap value in Maybe".into(),
                confidence: 95,
                infallible: true,
            },
            TypeConversion {
                from: "Maybe<T>".into(),
                to: "T".into(),
                template: "{value}?".into(),
                description: "Unwrap Maybe value (may fail)".into(),
                confidence: 80,
                infallible: false,
            },
            TypeConversion {
                from: "Maybe<T>".into(),
                to: "T".into(),
                template: "{value}.unwrap_or_default()".into(),
                description: "Unwrap Maybe or use default".into(),
                confidence: 85,
                infallible: true,
            },
            // Result conversions
            TypeConversion {
                from: "Result<T, E>".into(),
                to: "T".into(),
                template: "{value}?".into(),
                description: "Unwrap Result (propagate error)".into(),
                confidence: 90,
                infallible: false,
            },
            TypeConversion {
                from: "Result<T, E>".into(),
                to: "Maybe<T>".into(),
                template: "{value}.ok()".into(),
                description: "Convert Result to Maybe".into(),
                confidence: 85,
                infallible: true,
            },
            TypeConversion {
                from: "T".into(),
                to: "Result<T, E>".into(),
                template: "Ok({value})".into(),
                description: "Wrap value in Ok".into(),
                confidence: 95,
                infallible: true,
            },
        ]
        .into()
    }

    /// Build default syntax patterns for common errors
    fn default_syntax_patterns() -> List<SyntaxPattern> {
        vec![
            SyntaxPattern {
                description: "Missing semicolon".into(),
                fix: ";".into(),
                confidence: 95,
            },
            SyntaxPattern {
                description: "Missing closing brace".into(),
                fix: "}".into(),
                confidence: 90,
            },
            SyntaxPattern {
                description: "Missing closing parenthesis".into(),
                fix: ")".into(),
                confidence: 90,
            },
            SyntaxPattern {
                description: "Missing closing bracket".into(),
                fix: "]".into(),
                confidence: 90,
            },
            SyntaxPattern {
                description: "Missing colon in type annotation".into(),
                fix: ":".into(),
                confidence: 85,
            },
            SyntaxPattern {
                description: "Missing arrow in function return type".into(),
                fix: "->".into(),
                confidence: 80,
            },
            SyntaxPattern {
                description: "Missing equals in assignment".into(),
                fix: "=".into(),
                confidence: 85,
            },
            SyntaxPattern {
                description: "Missing comma in list".into(),
                fix: ",".into(),
                confidence: 80,
            },
        ]
        .into()
    }

    /// Register a custom type conversion
    pub fn register_type_conversion(&mut self, conversion: TypeConversion) {
        self.type_conversions.push(conversion);
    }

    /// Register a custom syntax pattern
    pub fn register_syntax_pattern(&mut self, pattern: SyntaxPattern) {
        self.syntax_patterns.push(pattern);
    }

    /// Suggest type-specific fixes for a type mismatch without generic context fallbacks.
    ///
    /// Returns actions grounded directly in the `expected`/`found` types
    /// (conversions, refinement checks, reference-mode adjustments, and callable
    /// computational-property bounds) while omitting context-only fallbacks like
    /// `"Consider changing the variable's type annotation"`.
    pub fn suggest_type_specific_fixes(
        &self,
        expected: &str,
        found: &str,
    ) -> List<RecoveryAction> {
        let mut suggestions = List::new();

        // Common type conversions (numeric, text, Maybe, collections)
        if let Some(conversion) = self.suggest_type_conversion(expected, found) {
            suggestions.push(RecoveryAction {
                description: conversion.0,
                code_change: Maybe::Some(conversion.1),
                confidence: 80,
                applicability: Applicability::Recommended,
            });
        }

        // Check for refinement type mismatch (callable property evidence is ignored)
        if self.is_refinement_mismatch(expected, found) {
            suggestions.push(RecoveryAction {
                description: Text::from(format!(
                    // `Int8.try_from(val)` — dot form; core/base/primitives.vr:6604
                    // declares it, core/text/text.vr:3928 calls it. (T1142)
                    "Add runtime check: {}.try_from(value)?",
                    expected
                )),
                code_change: Maybe::Some(Text::from(format!(
                    "{}.try_from({})?",
                    expected, "value"
                ))),
                confidence: 90,
                applicability: Applicability::HasPlaceholders,
            });

            suggestions.push(RecoveryAction {
                description: Text::from(format!(
                    "Use @verify annotation: @verify(value: {})",
                    expected
                )),
                code_change: Maybe::Some(Text::from(format!("@verify(value: {})", expected))),
                confidence: 75,
                applicability: Applicability::MaybeIncorrect,
            });
        }

        // Check for reference mode mismatch
        if let Some(description) = self.suggest_reference_fix(expected, found) {
            suggestions.push(RecoveryAction {
                description,
                // These are rendered types. There is no source expression
                // here from which to construct an applicable replacement.
                code_change: Maybe::None,
                confidence: 85,
                applicability: Applicability::Recommended,
            });
        }

        // Check for callable computational-property bound mismatch
        if let Some(description) = self.suggest_callable_bound_fix(expected, found) {
            suggestions.push(RecoveryAction {
                description,
                code_change: Maybe::None,
                confidence: 90,
                applicability: Applicability::Recommended,
            });
        }

        suggestions
    }

    /// Suggest fixes for a type mismatch error.
    pub fn suggest_fixes_for_type_mismatch(
        &self,
        expected: &str,
        found: &str,
        context: &str,
    ) -> List<RecoveryAction> {
        let mut suggestions = self.suggest_type_specific_fixes(expected, found);

        // Context-specific suggestions
        match context {
            "assignment" => {
                suggestions.push(RecoveryAction {
                    description: Text::from("Consider changing the variable's type annotation"),
                    code_change: Maybe::None,
                    confidence: 60,
                    applicability: Applicability::MaybeIncorrect,
                });
            }
            "return" => {
                suggestions.push(RecoveryAction {
                    description: Text::from("Consider changing the function's return type"),
                    code_change: Maybe::None,
                    confidence: 65,
                    applicability: Applicability::MaybeIncorrect,
                });
            }
            "function_call" => {
                suggestions.push(RecoveryAction {
                    description: Text::from("Check the function signature for parameter types"),
                    code_change: Maybe::None,
                    confidence: 70,
                    applicability: Applicability::MaybeIncorrect,
                });
            }
            _ => {}
        }

        suggestions
    }

    /// Suggest similar names for undefined identifiers.
    pub fn suggest_similar_names(&self, name: &str, available: &[Text]) -> List<Text> {
        let mut query = crate::name_distance::EditDistance::new(name);
        let mut suggestions: List<(&Text, usize)> = available.iter().filter_map(|candidate| {
            query.within(candidate, self.max_edit_distance).map(|distance| (candidate, distance))
        }).collect();
        suggestions.sort_by_key(|(_, distance)| *distance);
        suggestions.into_iter().map(|(name, _)| name.clone()).collect()
    }

    /// Generate a placeholder type for error recovery.
    pub fn placeholder_type(&self) -> Text {
        Text::from("_")
    }

    /// Check if types are compatible after inserting conversion.
    fn suggest_type_conversion(&self, expected: &str, found: &str) -> Maybe<(Text, Text)> {
        // Common conversions
        match (expected, found) {
            ("Text", "Int") => Maybe::Some((
                Text::from("Convert to string: value.to_string()"),
                Text::from("value.to_string()"),
            )),
            ("Int", "Text") => Maybe::Some((
                Text::from("Parse to integer: value.parse_int()?"),
                Text::from("value.parse_int()?"),
            )),
            ("Float", "Int") => Maybe::Some((
                Text::from("Convert to float: value as Float"),
                Text::from("value as Float"),
            )),
            ("Int", "Float") => Maybe::Some((
                Text::from("Truncate to integer: value as Int"),
                Text::from("value as Int"),
            )),
            ("Int", "Bool") => Maybe::Some((
                Text::from("Convert bool to integer: if value { 1 } else { 0 }"),
                Text::from("if value { 1 } else { 0 }"),
            )),
            ("Bool", "Int") => Maybe::Some((
                Text::from("Convert integer to bool: value != 0"),
                Text::from("value != 0"),
            )),
            ("Text", "Char") => Maybe::Some((
                Text::from("Convert char to text: value.to_string()"),
                Text::from("value.to_string()"),
            )),
            (e, f)
                if e.strip_prefix("List<")
                    .and_then(|s| s.strip_suffix('>'))
                    .is_some_and(|elem| {
                        f.strip_prefix('[')
                            .and_then(|s| s.strip_suffix(']'))
                            .is_some_and(|slice_elem| !slice_elem.contains(';') && slice_elem == elem)
                    }) =>
            {
                Maybe::Some((
                    Text::from("Collect slice into a list: value.to_list()"),
                    Text::from("value.to_list()"),
                ))
            }
            (e, f) if e.starts_with("Maybe<") && !f.starts_with("Maybe<") => Maybe::Some((
                Text::from("Wrap in Maybe: Maybe.Some(value)"),
                Text::from("Maybe.Some(value)"),
            )),
            (e, f) if !e.starts_with("Maybe<") && f.starts_with("Maybe<") => Maybe::Some((
                Text::from("Unwrap Maybe: value? or value.unwrap()"),
                Text::from("value?"),
            )),
            _ => Maybe::None,
        }
    }

    /// Split trailing callable computational-property evidence
    /// (`" [bound: ...; observed: ...]"`), if present, from a rendered type.
    fn split_callable_evidence(type_str: &str) -> (&str, Option<(&str, &str)>) {
        let trimmed = type_str.trim();
        let Some(without_close) = trimmed.strip_suffix(']') else {
            return (trimmed, None);
        };
        let Some(start) = without_close.rfind("[bound:") else {
            return (trimmed, None);
        };
        let inner = &without_close[start + "[bound:".len()..];
        let Some((bound, observed)) = inner.split_once("; observed:") else {
            return (trimmed, None);
        };
        (trimmed[..start].trim_end(), Some((bound.trim(), observed.trim())))
    }

    /// Find the first top-level `{` outside `<...>`, `[...]`, and `(...)`.
    ///
    /// Callable property evidence (`[bound: excludes {Async}; observed: unknown]`),
    /// generic arguments (`List<Int{x > 0}>`), and function parameter refinements
    /// live inside delimiters and must not be mistaken for a top-level refinement.
    fn find_top_level_refinement_brace(type_str: &str) -> Option<usize> {
        let mut angle_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut paren_depth = 0usize;

        for (idx, ch) in type_str.char_indices() {
            match ch {
                '<' => angle_depth += 1,
                '>' => angle_depth = angle_depth.saturating_sub(1),
                '[' => bracket_depth += 1,
                ']' => bracket_depth = bracket_depth.saturating_sub(1),
                '(' => paren_depth += 1,
                ')' => paren_depth = paren_depth.saturating_sub(1),
                '{' if angle_depth == 0 && bracket_depth == 0 && paren_depth == 0 => {
                    return Some(idx);
                }
                _ => {}
            }
        }
        None
    }

    /// Parse a rendered computational-property set (`"Pure"` or `"{Async, IO}"`).
    fn parse_property_set(spec: &str) -> List<&str> {
        let trimmed = spec.trim();
        if trimmed.is_empty() || trimmed == "Pure" || trimmed == "{}" {
            return List::new();
        }
        let inner = trimmed
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .unwrap_or(trimmed);
        inner
            .split(',')
            .map(str::trim)
            .filter(|p| !p.is_empty() && *p != "Pure")
            .collect()
    }

    /// Suggest placeholder-free guidance when a callable fails a computational
    /// property bound (`[bound: ...; observed: ...]`).
    pub fn suggest_callable_bound_fix(&self, expected: &str, found: &str) -> Maybe<Text> {
        let (_exp_base, exp_ev) = Self::split_callable_evidence(expected);
        let (found_base, found_ev) = Self::split_callable_evidence(found);

        let Some((exp_bound, _exp_observed)) = exp_ev else {
            return Maybe::None;
        };

        if exp_bound == "unrestricted" {
            return Maybe::None;
        }

        // Only give callable-bound guidance when the found type is actually a callable.
        let found_is_callable = found_ev.is_some()
            || found_base.starts_with("fn(")
            || found_base.starts_with("async fn(")
            || found_base.starts_with("pure fn(");
        if !found_is_callable {
            return Maybe::None;
        }

        let (found_bound, found_observed) = match found_ev {
            Some(ev) => ev,
            None if found_base.starts_with("async fn(") => ("unrestricted", "{Async}"),
            None => ("unrestricted", "unknown"),
        };

        if let Some(forbidden_spec) = exp_bound.strip_prefix("excludes ") {
            let forbidden = Self::parse_property_set(forbidden_spec);
            let forbids_async = forbidden.iter().any(|p| *p == "Async");

            if found_observed == "unknown" {
                let satisfied_by_found_bound = if let Some(found_forbids) =
                    found_bound.strip_prefix("excludes ")
                {
                    let found_excluded = Self::parse_property_set(found_forbids);
                    forbidden.iter().all(|p| found_excluded.contains(p))
                } else if let Some(found_allows) = found_bound.strip_prefix("at most ") {
                    let found_allowed = Self::parse_property_set(found_allows);
                    forbidden.iter().all(|p| !found_allowed.contains(p))
                } else {
                    false
                };

                if satisfied_by_found_bound {
                    return Maybe::None;
                }

                if forbids_async {
                    return Maybe::Some(Text::from(
                        "This position requires a provably synchronous (non-`async`) callable; \
                         pass a concrete non-`async` function or closure directly, or tighten \
                         the callable's signature so it cannot suspend",
                    ));
                }

                return Maybe::Some(Text::from(format!(
                    "Computational property bound mismatch: this position requires `{exp_bound}` \
                     (such as a `pure fn` or matching property bound), but the callable's \
                     properties are unknown; pass a concrete compliant function/closure or \
                     tighten its signature"
                )));
            }

            let observed_props = Self::parse_property_set(found_observed);
            let violates_async = forbids_async && observed_props.iter().any(|p| *p == "Async");
            let has_violation = forbidden.iter().any(|p| observed_props.contains(p));
            if !has_violation {
                return Maybe::None;
            }

            if violates_async {
                return Maybe::Some(Text::from(
                    "The passed callable is `async` and may suspend where synchronous execution \
                     is required; pass a non-`async` function or closure, or await the async \
                     work before calling",
                ));
            }

            return Maybe::Some(Text::from(format!(
                "Computational property bound mismatch: expected a callable with `{exp_bound}` \
                 (e.g. `pure fn`), but observed properties `{found_observed}` violate this \
                 restriction"
            )));
        }

        if let Some(allowed_spec) = exp_bound.strip_prefix("at most ") {
            let allowed = Self::parse_property_set(allowed_spec);

            if found_observed == "unknown" {
                let satisfied_by_found_bound = if let Some(found_allows) =
                    found_bound.strip_prefix("at most ")
                {
                    let found_allowed = Self::parse_property_set(found_allows);
                    found_allowed.iter().all(|p| allowed.contains(p))
                } else {
                    false
                };

                if satisfied_by_found_bound {
                    return Maybe::None;
                }

                if allowed.is_empty() {
                    return Maybe::Some(Text::from(
                        "Computational property bound mismatch: this position requires a `pure fn` \
                         (`at most Pure`), but the callable's properties are unknown; pass a \
                         concrete `pure fn` or closure, or tighten its signature",
                    ));
                }

                return Maybe::Some(Text::from(format!(
                    "Computational property bound mismatch: this position requires `{exp_bound}` \
                     (e.g. `pure fn` or a matching property bound), but the callable's properties \
                     are unknown; pass a concrete compliant callable or tighten its signature"
                )));
            }

            let observed_props = Self::parse_property_set(found_observed);
            let disallowed: List<&str> = observed_props
                .iter()
                .copied()
                .filter(|p| !allowed.contains(p))
                .collect();
            if disallowed.is_empty() {
                return Maybe::None;
            }

            if disallowed.contains(&"Async") {
                return Maybe::Some(Text::from(format!(
                    "The passed callable is `async` and may suspend, violating the `{exp_bound}` \
                     computational property bound; pass a non-`async` callable or await the \
                     async work first"
                )));
            }

            return Maybe::Some(Text::from(format!(
                "Computational property bound mismatch: expected a callable with `{exp_bound}` \
                 (e.g. `pure fn`), but observed properties `{found_observed}` exceed the allowed \
                 bound"
            )));
        }

        Maybe::None
    }

    /// Check if this is a refinement type mismatch.
    ///
    /// A refinement type mismatch occurs when two types have the same base type
    /// but different constraints. For example:
    /// - `Int{x > 0}` vs `Int{x >= 0}` (same base `Int`, different constraints)
    /// - `Float{x != 0}` vs `Float` (one has constraint, one doesn't)
    ///
    /// Callable property evidence suffixes (`[bound: ...; observed: ...]`) are
    /// stripped first so property-set braces like `{Async}` are never mistaken
    /// for refinement predicates.
    ///
    /// This function recognizes several refinement type syntaxes:
    /// - `Type{constraint}` - inline refinement
    /// - `Type where constraint` - where-clause refinement
    /// - `Type{pred1, pred2}` - multiple predicates
    fn is_refinement_mismatch(&self, expected: &str, found: &str) -> bool {
        let (expected_clean, _) = Self::split_callable_evidence(expected);
        let (found_clean, _) = Self::split_callable_evidence(found);

        // Extract base type from both, handling multiple refinement syntaxes
        let expected_base = self.extract_base_type(expected_clean);
        let found_base = self.extract_base_type(found_clean);

        // Check if at least one type has refinement syntax
        let expected_has_refinement = self.has_refinement_syntax(expected_clean);
        let found_has_refinement = self.has_refinement_syntax(found_clean);

        // It's a refinement mismatch if:
        // 1. At least one type has refinement syntax
        // 2. The base types are the same
        (expected_has_refinement || found_has_refinement) && expected_base == found_base
    }

    /// Extract the base type from a potentially refined type.
    ///
    /// Handles the following syntaxes:
    /// - `Type{constraint}` -> `Type`
    /// - `Type where constraint` -> `Type`
    /// - `Maybe<Type{constraint}>` -> `Maybe<Type>`
    fn extract_base_type<'a>(&self, type_str: &'a str) -> &'a str {
        let (trimmed, _) = Self::split_callable_evidence(type_str);

        // Handle `Type{constraint}` syntax outside `<...>`, `[...]`, and `(...)`
        if let Some(brace_pos) = Self::find_top_level_refinement_brace(trimmed) {
            return trimmed[..brace_pos].trim();
        }

        // Handle `Type where constraint` syntax
        if let Some(where_pos) = trimmed.find(" where ") {
            return trimmed[..where_pos].trim();
        }

        // No refinement syntax found, return the whole type
        trimmed
    }

    /// Check if a type string contains refinement syntax.
    fn has_refinement_syntax(&self, type_str: &str) -> bool {
        let (trimmed, _) = Self::split_callable_evidence(type_str);

        // Check for top-level `{constraint}` syntax (ignoring `[bound: ...]` etc.)
        if let Some(brace_pos) = Self::find_top_level_refinement_brace(trimmed) {
            if trimmed[brace_pos + 1..].contains('}') {
                return true;
            }
        }

        // Check for `where` syntax
        if trimmed.contains(" where ") {
            return true;
        }

        false
    }

    fn suggest_reference_fix(&self, expected: &str, found: &str) -> Maybe<Text> {
        fn referent(rendered: &str) -> Option<&str> {
            let inner = rendered.strip_prefix('&')?;
            let inner = inner.strip_prefix("checked ").or_else(|| inner.strip_prefix("unsafe ")).unwrap_or(inner);
            Some(inner.strip_prefix("mut ").unwrap_or(inner))
        }
        match (referent(expected), referent(found)) {
            (Some(exp_inner), Some(found_inner))
                if expected != found && (exp_inner == found_inner || exp_inner == "_") =>
            {
                Some(
                    format!(
                        "Reference permission or tier mismatch: expected `{expected}`, found `{found}`; \
                         adjust the borrow mutability or reference tier"
                    )
                    .into(),
                )
            }
            (Some(inner), _) if inner == found || inner == "_" =>
                Some(format!("Add reference with the required type `{expected}`").into()),
            (_, Some(inner)) if inner == expected =>
                Some(format!("Dereference the `{found}` operand to obtain `{expected}`").into()),
            _ => None,
        }
    }

    /// Suggest fixes for a syntax error based on common patterns.
    ///
    /// Analyzes the error context and suggests likely missing tokens.
    pub fn suggest_syntax_fixes(&self, error_context: &SyntaxErrorContext) -> List<RecoveryAction> {
        let mut suggestions = List::new();

        // Match against known patterns
        for pattern in &self.syntax_patterns {
            if self.matches_pattern(error_context, pattern) {
                suggestions.push(RecoveryAction {
                    description: pattern.description.clone(),
                    code_change: Maybe::Some(pattern.fix.clone()),
                    confidence: pattern.confidence,
                    applicability: if pattern.confidence >= 90 {
                        Applicability::Recommended
                    } else {
                        Applicability::MaybeIncorrect
                    },
                });
            }
        }

        // Context-specific recovery
        match &error_context.kind {
            SyntaxErrorKind::UnexpectedToken { expected, found } => {
                if let Some(fix) = self.suggest_token_insertion(expected, found) {
                    suggestions.push(fix);
                }
            }
            SyntaxErrorKind::UnexpectedEof { expected } => {
                for exp in expected {
                    suggestions.push(RecoveryAction {
                        description: Text::from(format!("Insert missing '{}'", exp)),
                        code_change: Maybe::Some(exp.clone()),
                        confidence: 85,
                        applicability: Applicability::Recommended,
                    });
                }
            }
            SyntaxErrorKind::InvalidExpression { hint } => {
                if let Some(h) = hint {
                    suggestions.push(RecoveryAction {
                        description: h.clone(),
                        code_change: Maybe::None,
                        confidence: 70,
                        applicability: Applicability::MaybeIncorrect,
                    });
                }
            }
            SyntaxErrorKind::MismatchedDelimiter { opening, closing } => {
                suggestions.push(RecoveryAction {
                    description: Text::from(format!(
                        "Add closing '{}' to match opening '{}'",
                        closing, opening
                    )),
                    code_change: Maybe::Some(closing.clone()),
                    confidence: 95,
                    applicability: Applicability::Recommended,
                });
            }
        }

        suggestions
    }

    /// Check if a syntax error context matches a known pattern
    fn matches_pattern(&self, context: &SyntaxErrorContext, pattern: &SyntaxPattern) -> bool {
        // Simple keyword-based matching
        let desc_lower = pattern.description.to_lowercase();

        match &context.kind {
            SyntaxErrorKind::UnexpectedToken { expected, .. } => {
                for exp in expected {
                    if desc_lower.contains(&exp.to_lowercase()) {
                        return true;
                    }
                }
            }
            SyntaxErrorKind::UnexpectedEof { expected } => {
                for exp in expected {
                    if desc_lower.contains(&exp.to_lowercase()) {
                        return true;
                    }
                }
            }
            _ => {}
        }
        false
    }

    /// Suggest a token insertion based on expected vs found
    fn suggest_token_insertion(&self, expected: &[Text], found: &str) -> Option<RecoveryAction> {
        // Common insertion suggestions
        if expected.iter().any(|e| e == ";") && !found.contains(';') {
            return Some(RecoveryAction {
                description: Text::from("Insert semicolon before this token"),
                code_change: Maybe::Some(Text::from(";")),
                confidence: 95,
                applicability: Applicability::Recommended,
            });
        }

        if expected.iter().any(|e| e == ",") && !found.contains(',') {
            return Some(RecoveryAction {
                description: Text::from("Insert comma to separate items"),
                code_change: Maybe::Some(Text::from(",")),
                confidence: 90,
                applicability: Applicability::Recommended,
            });
        }

        None
    }

    /// Suggest fixes for an undefined identifier.
    ///
    /// Uses Levenshtein distance and other heuristics to find similar names.
    pub fn suggest_fixes_for_undefined_name(
        &self,
        name: &str,
        available_names: &[Text],
        available_types: &[Text],
        context: NameContext,
    ) -> List<RecoveryAction> {
        let mut suggestions = List::new();

        // Find similar names using edit distance
        let similar = self.suggest_similar_names(name, available_names);
        for (i, sim) in similar.iter().enumerate() {
            let confidence = 90 - (i * 5) as u8; // Decrease confidence for later suggestions
            suggestions.push(RecoveryAction {
                description: Text::from(format!("Did you mean '{}'?", sim)),
                code_change: Maybe::Some(sim.clone()),
                confidence: confidence.max(50),
                applicability: Applicability::Recommended,
            });
        }

        // Context-specific suggestions
        match context {
            NameContext::Variable => {
                suggestions.push(RecoveryAction {
                    description: Text::from(format!("Declare variable: let {} = ...", name)),
                    code_change: Maybe::Some(Text::from(format!("let {} = ", name))),
                    confidence: 60,
                    applicability: Applicability::HasPlaceholders,
                });
            }
            NameContext::Function => {
                suggestions.push(RecoveryAction {
                    description: Text::from(format!("Define function: fn {}() {{ ... }}", name)),
                    code_change: Maybe::Some(Text::from(format!("fn {}() {{\n    \n}}", name))),
                    confidence: 55,
                    applicability: Applicability::HasPlaceholders,
                });
            }
            NameContext::Type => {
                // Check if it might be a typo for a built-in type
                let builtin_types = vec![
                    "Int", "Float", "Bool", "Text", "Char", "List", "Map", "Set", "Maybe", "Result",
                ];
                for bt in builtin_types {
                    let dist = levenshtein_distance(name, bt);
                    if dist <= 2 {
                        suggestions.push(RecoveryAction {
                            description: Text::from(format!(
                                "Did you mean built-in type '{}'?",
                                bt
                            )),
                            code_change: Maybe::Some(Text::from(bt)),
                            confidence: 95 - (dist * 10) as u8,
                            applicability: Applicability::Recommended,
                        });
                    }
                }

                // Suggest defining a new type
                suggestions.push(RecoveryAction {
                    description: Text::from(format!("Define type: type {} is ...", name)),
                    code_change: Maybe::Some(Text::from(format!("type {} is", name))),
                    confidence: 50,
                    applicability: Applicability::HasPlaceholders,
                });
            }
            NameContext::Module => {
                suggestions.push(RecoveryAction {
                    description: Text::from(format!("Import module: mount {}", name)),
                    code_change: Maybe::Some(Text::from(format!("mount {}", name))),
                    confidence: 65,
                    applicability: Applicability::MaybeIncorrect,
                });
            }
            NameContext::Context => {
                // Check available contexts
                let similar_contexts = self.suggest_similar_names(name, available_types);
                for ctx in similar_contexts.iter().take(3) {
                    suggestions.push(RecoveryAction {
                        description: Text::from(format!("Did you mean context '{}'?", ctx)),
                        code_change: Maybe::Some(ctx.clone()),
                        confidence: 85,
                        applicability: Applicability::Recommended,
                    });
                }
            }
        }

        suggestions
    }

    /// Suggest fixes for an arity mismatch (wrong number of arguments).
    pub fn suggest_fixes_for_arity_mismatch(
        &self,
        function_name: &str,
        expected: usize,
        found: usize,
        param_names: &[Text],
    ) -> List<RecoveryAction> {
        let mut suggestions = List::new();

        if found < expected {
            // Too few arguments
            let missing_count = expected - found;
            let missing_params: List<&Text> = param_names.iter().skip(found).collect();

            if !missing_params.is_empty() {
                let missing_str = missing_params
                    .iter()
                    .map(|p| p.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                suggestions.push(RecoveryAction {
                    description: Text::from(format!(
                        "Add {} missing argument{}: {}",
                        missing_count,
                        if missing_count > 1 { "s" } else { "" },
                        missing_str
                    )),
                    code_change: Maybe::None,
                    confidence: 85,
                    applicability: Applicability::HasPlaceholders,
                });
            }

            suggestions.push(RecoveryAction {
                description: Text::from(format!(
                    "Function '{}' expects {} argument{}, but {} {} provided",
                    function_name,
                    expected,
                    if expected != 1 { "s" } else { "" },
                    found,
                    if found != 1 { "were" } else { "was" }
                )),
                code_change: Maybe::None,
                confidence: 95,
                applicability: Applicability::MaybeIncorrect,
            });
        } else {
            // Too many arguments
            let extra_count = found - expected;
            suggestions.push(RecoveryAction {
                description: Text::from(format!(
                    "Remove {} extra argument{}",
                    extra_count,
                    if extra_count > 1 { "s" } else { "" }
                )),
                code_change: Maybe::None,
                confidence: 85,
                applicability: Applicability::MaybeIncorrect,
            });

            suggestions.push(RecoveryAction {
                description: Text::from(format!(
                    "Function '{}' expects {} argument{}, but {} {} provided",
                    function_name,
                    expected,
                    if expected != 1 { "s" } else { "" },
                    found,
                    if found != 1 { "were" } else { "was" }
                )),
                code_change: Maybe::None,
                confidence: 95,
                applicability: Applicability::MaybeIncorrect,
            });
        }

        suggestions
    }

    /// Create recovery state for continuing compilation after an error.
    pub fn create_recovery_state(&self, error_kind: &ErrorKind) -> RecoveryState {
        match error_kind {
            ErrorKind::Type => RecoveryState {
                placeholder_type: self.placeholder_type(),
                can_continue: true,
                severity: RecoverySeverity::Recoverable,
            },
            ErrorKind::Name => RecoveryState {
                placeholder_type: Text::from("_unknown"),
                can_continue: true,
                severity: RecoverySeverity::Recoverable,
            },
            ErrorKind::Syntax => RecoveryState {
                placeholder_type: Text::from("_error"),
                can_continue: false,
                severity: RecoverySeverity::Fatal,
            },
            ErrorKind::Semantic => RecoveryState {
                placeholder_type: self.placeholder_type(),
                can_continue: true,
                severity: RecoverySeverity::Warning,
            },
        }
    }
}

/// Context for syntax error recovery
#[derive(Debug, Clone)]
pub struct SyntaxErrorContext {
    /// Kind of syntax error
    pub kind: SyntaxErrorKind,
    /// Line number where error occurred
    pub line: usize,
    /// Column number where error occurred
    pub column: usize,
    /// Surrounding source context (if available)
    pub context: Option<Text>,
}

/// Kind of syntax error
#[derive(Debug, Clone)]
pub enum SyntaxErrorKind {
    /// Unexpected token encountered
    UnexpectedToken { expected: List<Text>, found: Text },
    /// Unexpected end of file
    UnexpectedEof { expected: List<Text> },
    /// Invalid expression
    InvalidExpression { hint: Option<Text> },
    /// Mismatched delimiter
    MismatchedDelimiter { opening: Text, closing: Text },
}

/// Context for name resolution
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameContext {
    /// Variable name
    Variable,
    /// Function name
    Function,
    /// Type name
    Type,
    /// Module name
    Module,
    /// Context name (for context system)
    Context,
}

/// Kind of error for recovery purposes
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    /// Type error
    Type,
    /// Name resolution error
    Name,
    /// Syntax error
    Syntax,
    /// Semantic error
    Semantic,
}

/// Recovery state after an error
#[derive(Debug, Clone)]
pub struct RecoveryState {
    /// Placeholder type to use for continued type checking
    pub placeholder_type: Text,
    /// Whether compilation can continue
    pub can_continue: bool,
    /// Severity of the recovery
    pub severity: RecoverySeverity,
}

/// Severity of error recovery
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecoverySeverity {
    /// Error can be recovered from without issues
    Recoverable,
    /// Error causes a warning but compilation can continue
    Warning,
    /// Error is fatal and compilation should stop
    Fatal,
}

impl Default for ErrorRecovery {
    fn default() -> Self {
        Self::new()
    }
}

/// A suggested recovery action for a compiler error.
#[derive(Debug, Clone, PartialEq)]
pub struct RecoveryAction {
    /// Human-readable description of the fix
    pub description: Text,
    /// Optional code change to apply
    pub code_change: Maybe<Text>,
    /// Confidence score (0-100)
    pub confidence: u8,
    /// How safely this can be auto-applied
    pub applicability: Applicability,
}

impl RecoveryAction {
    /// Convert to a diagnostic suggestion.
    pub fn to_suggestion(&self) -> Suggestion {
        let mut builder = SuggestionBuilder::new(self.description.clone());

        if let Maybe::Some(ref code) = self.code_change {
            let snippet = CodeSnippet::new(code.as_str());
            builder = builder.add_snippet(snippet);
        }

        builder.build()
    }

    /// Check if this action can be auto-applied.
    pub fn is_auto_applicable(&self) -> bool {
        self.applicability.is_safe_to_apply()
    }

    /// Get a ranking score for sorting suggestions.
    pub fn ranking_score(&self) -> u32 {
        let mut score = self.confidence as u32 * 100;

        // Prefer machine-applicable suggestions
        if self.is_auto_applicable() {
            score += 1000;
        }

        // Prefer suggestions with concrete code changes
        if self.code_change.is_some() {
            score += 500;
        }

        score
    }
}

/// Compute Levenshtein distance between two strings.
use crate::name_distance::levenshtein_distance;

/// Partial compilation state for error recovery.
#[derive(Debug, Clone)]
pub struct PartialCompilation {
    /// Successfully compiled items
    pub valid_items: List<Text>,
    /// Items with errors (using placeholders)
    pub partial_items: List<Text>,
    /// Total errors encountered
    pub error_count: usize,
    /// Whether compilation can proceed to next phase
    pub can_continue: bool,
}

impl PartialCompilation {
    /// Create a new partial compilation state.
    pub fn new() -> Self {
        Self {
            valid_items: List::new(),
            partial_items: List::new(),
            error_count: 0,
            can_continue: true,
        }
    }

    /// Add a successfully compiled item.
    pub fn add_valid(&mut self, item: Text) {
        self.valid_items.push(item);
    }

    /// Add an item with errors.
    pub fn add_partial(&mut self, item: Text) {
        self.partial_items.push(item);
        self.error_count += 1;
    }

    /// Check if too many errors to continue.
    pub fn should_stop(&self) -> bool {
        !self.can_continue || self.error_count > 100
    }

    /// Get completion percentage.
    pub fn completion_percentage(&self) -> u8 {
        let total = self.valid_items.len() + self.partial_items.len();
        if total == 0 {
            return 0;
        }
        ((self.valid_items.len() * 100) / total) as u8
    }
}

impl Default for PartialCompilation {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Rust-to-Verum Migration Helpers
// ============================================================================

/// Mapping from Rust keywords to their Verum equivalents.
/// Used by the parser and type checker to generate helpful migration messages.
pub static RUST_KEYWORD_MAP: &[(&str, &str)] = &[
    ("struct", "type Name is { ... }"),
    ("enum", "type Name is A | B(T) | C { ... }"),
    ("trait", "type Name is protocol { ... }"),
    ("impl", "implement"),
    ("use", "mount"),
    ("mod", "module"),
    ("crate", "cog"),
    ("pub(crate)", "internal"),
    ("pub(super)", "protected"),
    ("derive", "@derive(...)"),
    ("repr", "@repr(...)"),
    ("cfg", "@cfg(...)"),
];

/// Mapping from Rust type names to Verum semantic type names.
pub static RUST_TYPE_MAP: &[(&str, &str)] = &[
    ("String", "Text"),
    ("&str", "Text"),
    ("Vec", "List"),
    ("HashMap", "Map"),
    ("HashSet", "Set"),
    ("BTreeMap", "Map"),
    ("BTreeSet", "Set"),
    ("Box", "Heap"),
    ("Rc", "Shared"),
    ("Arc", "Shared"),
    ("Option", "Maybe"),
    ("Cell", "Mut"),
    ("RefCell", "Mut"),
];

/// Mapping from Rust macro calls to Verum equivalents.
pub static RUST_MACRO_MAP: &[(&str, &str)] = &[
    ("println!", "print(...)"),
    ("print!", "print(...) (without !)"),
    ("eprintln!", "eprint(...)"),
    ("eprint!", "eprint(...) (without !)"),
    ("format!", "f\"...\" (format string literal)"),
    ("panic!", "panic(...)"),
    ("assert!", "assert(...)"),
    ("assert_eq!", "assert_eq(...)"),
    ("assert_ne!", "assert_ne(...)"),
    ("unreachable!", "unreachable()"),
    ("unimplemented!", "unimplemented()"),
    ("todo!", "todo()"),
    ("vec!", "List(...) or [a, b, c]"),
    ("dbg!", "debug(...)"),
    ("matches!", "x is Pattern (is operator)"),
    ("include_str!", "@include_str(...)"),
    ("include_bytes!", "@include_bytes(...)"),
];

/// Check if a type name is a Rust type and return the Verum equivalent.
pub fn rust_type_suggestion(name: &str) -> Option<&'static str> {
    for (rust_name, verum_name) in RUST_TYPE_MAP {
        if *rust_name == name {
            return Some(verum_name);
        }
    }
    None
}

/// Check if a macro name is a Rust macro and return the Verum equivalent.
pub fn rust_macro_suggestion(name: &str) -> Option<&'static str> {
    for (rust_name, verum_name) in RUST_MACRO_MAP {
        if *rust_name == name {
            return Some(verum_name);
        }
    }
    None
}

/// Check if a keyword is a Rust keyword and return the Verum equivalent.
pub fn rust_keyword_suggestion(name: &str) -> Option<&'static str> {
    for (rust_kw, verum_kw) in RUST_KEYWORD_MAP {
        if *rust_kw == name {
            return Some(verum_kw);
        }
    }
    None
}

/// Find the closest matching name from a list of candidates.
/// Returns None if no candidate is within the edit distance threshold.
pub fn find_closest_name<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    max_distance: usize,
) -> Option<&'a str> {
    let mut best_match: Option<&str> = None;
    let mut best_distance = usize::MAX;
    let mut query = crate::name_distance::EditDistance::new(name);

    for candidate in candidates {
        let Some(distance) = query.within(candidate, max_distance.min(best_distance)) else { continue; };
        if distance < best_distance {
            best_distance = distance;
            best_match = Some(candidate);
        }
    }

    best_match
}
