//! Tests for compile-time meta & quote-hygiene error codes (`M400`–`M409`)
//! and `'M'` prefix recognition in `verum_error::registry`.

use verum_error::registry::{
    by_category, is_error_code, is_known, lookup, ErrorCategory, REGISTRY,
};

#[test]
fn m400_through_m409_are_all_registered_with_complete_metadata() {
    let expected: &[(&str, &str)] = &[
        ("M400", "splice"),
        ("M401", "quote"),
        ("M402", "capture"),
        ("M403", "gensym"),
        ("M404", "scope"),
        ("M405", "stage"),
        ("M406", "lift"),
        ("M407", "stage"),
        ("M408", "capture"),
        ("M409", "repetition"),
    ];

    for (code, keyword) in expected {
        assert!(is_error_code(code), "{code} must be recognized by is_error_code");
        assert!(is_known(code), "{code} must be known in registry");

        let entry = lookup(code).unwrap_or_else(|| panic!("{code} must be registered"));
        assert_eq!(entry.code, *code);
        assert_eq!(entry.category, ErrorCategory::Meta);
        assert_eq!(entry.category.label(), "meta");
        assert!(
            !entry.description.is_empty(),
            "{code} description must not be empty"
        );
        assert!(
            entry.description.to_ascii_lowercase().contains(keyword),
            "{code} description {:?} should mention {:?}",
            entry.description,
            keyword
        );
    }
}

#[test]
fn is_error_code_recognizes_m_prefix_alongside_e_and_w() {
    // Positive cases
    assert!(is_error_code("M400"));
    assert!(is_error_code("M402"));
    assert!(is_error_code("M409"));
    assert!(is_error_code("M000"));
    assert!(is_error_code("M0402"));
    assert!(is_error_code("E400"));
    assert!(is_error_code("E1001"));
    assert!(is_error_code("W0319"));

    // Negative controls
    assert!(!is_error_code("M40"));
    assert!(!is_error_code("M40000"));
    assert!(!is_error_code("m402"));
    assert!(!is_error_code("Meta"));
    assert!(!is_error_code("M40A"));
    assert!(!is_error_code("X402"));
    assert!(!is_error_code(""));
}

#[test]
fn by_category_meta_contains_sorted_m400_band() {
    let meta_entries = by_category(ErrorCategory::Meta);
    assert!(
        meta_entries.len() >= 10,
        "Meta category should contain at least M400–M409, got {}",
        meta_entries.len()
    );

    for window in meta_entries.windows(2) {
        assert!(
            window[0].numeric <= window[1].numeric,
            "by_category(Meta) must be sorted by numeric key: {} ({}) > {} ({})",
            window[0].code,
            window[0].numeric,
            window[1].code,
            window[1].numeric
        );
    }

    for n in 400..=409 {
        let code = format!("M{n}");
        assert!(
            meta_entries.iter().any(|e| e.code == code),
            "by_category(Meta) must include {code}"
        );
    }
}

#[test]
fn every_registry_entry_has_complete_metadata() {
    for (&key, entry) in REGISTRY.iter() {
        assert_eq!(key, entry.code, "map key must match entry.code");
        assert!(
            !entry.description.trim().is_empty(),
            "{key} must have a non-empty description"
        );
        assert!(
            !entry.category.label().is_empty(),
            "{key} must have a non-empty category label"
        );
        assert_eq!(lookup(key).map(|e| e.code), Some(key));
    }
}
