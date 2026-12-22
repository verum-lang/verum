//! Audit every standard-library @vbc selector against the same authority
//! used by type checking and lowering. Preserve coverage of cell operations
//! whose field-level implementation is selected before ordinary lookup.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use verum_vbc::intrinsics::{lookup_intrinsic, source::CELL_OPERATIONS};

fn core_dir() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../core"))
}

/// Retired to empty: every live `@vbc(...)` call site in `core/` now resolves
/// to a registered intrinsic or one of `CELL_OPERATIONS`.
const KNOWN_UNREGISTERED: &[&str] = &[];

/// Every `@vbc(NAME` bareword under `core/`, with the file that spells it.
fn collect_vbc_names(dir: &Path, out: &mut Vec<(String, String)>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_vbc_names(&path, out);
        } else if path.extension().is_some_and(|e| e == "vr") {
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            // Strip `//` comments before scanning. Prose that SPELLS an
            // intrinsic — "this previously called `@vbc(REGEX_FIND_ALL, ..)`"
            // — is not a call site, and counting it made this gate fail on a
            // comment explaining a fix it had just prompted. A `//` inside a
            // string literal on the same line as a real `@vbc(` would hide
            // that call; no such line exists, and the alternative is a gate
            // that forbids documenting an intrinsic by name.
            let code: String = text
                .lines()
                .map(|l| l.split_once("//").map_or(l, |(before, _)| before))
                .collect::<Vec<_>>()
                .join("\n");
            let mut rest = code.as_str();
            while let Some(at) = rest.find("@vbc(") {
                rest = &rest[at + 5..];
                let name: String = rest
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    out.push((name, path.display().to_string()));
                }
            }
        }
    }
}

#[test]
fn no_new_unregistered_vbc_intrinsics_in_the_stdlib() {
    let mut names = Vec::new();
    collect_vbc_names(&core_dir(), &mut names);
    assert!(
        names.len() > 100,
        "found only {} `@vbc` call sites under {} — the walk did not run, and \
         an empty walk would pass this gate vacuously",
        names.len(),
        core_dir().display()
    );

    let mut unexpected: Vec<String> = names
        .iter()
        .filter(|(n, _)| {
            lookup_intrinsic(n).is_none()
                && !CELL_OPERATIONS.contains(&n.as_str())
                && !KNOWN_UNREGISTERED.contains(&n.as_str())
        })
        .map(|(n, f)| format!("{n} ({f})"))
        .collect();
    unexpected.sort();
    unexpected.dedup();

    assert!(
        unexpected.is_empty(),
        "{} new `@vbc` name(s) have no registered implementation:\n  {}\n\nCorrect the selector or register its implementation.",
        unexpected.len(),
        unexpected.join("\n  ")
    );
}

#[test]
fn the_known_unregistered_list_has_no_stale_entries() {
    let fixed: Vec<&str> = KNOWN_UNREGISTERED
        .iter()
        .copied()
        .filter(|n| lookup_intrinsic(n).is_some())
        .collect();
    assert!(
        fixed.is_empty(),
        "{} name(s) are now registered and must be deleted from \
         KNOWN_UNREGISTERED so the ratchet keeps tightening: {:?}",
        fixed.len(),
        fixed
    );

    let mut seen = BTreeSet::new();
    for n in KNOWN_UNREGISTERED {
        assert!(seen.insert(*n), "duplicate entry in KNOWN_UNREGISTERED: {n}");
    }
}

#[test]
fn the_known_unregistered_list_has_no_unused_entries() {
    let mut names = Vec::new();
    collect_vbc_names(&core_dir(), &mut names);
    let used: BTreeSet<&str> = names.iter().map(|(n, _)| n.as_str()).collect();
    assert!(!used.is_empty(), "the walk did not run");

    let unused: Vec<&str> = KNOWN_UNREGISTERED
        .iter()
        .copied()
        .filter(|n| !used.contains(n))
        .collect();
    assert!(
        unused.is_empty(),
        "{} name(s) are no longer called from the stdlib and must be deleted \
         from KNOWN_UNREGISTERED: {:?}\n\nThe list tracks live silent-nil call \
         sites; a stale entry overstates the remaining debt and hides the fact \
         that one was retired.",
        unused.len(),
        unused
    );
}
