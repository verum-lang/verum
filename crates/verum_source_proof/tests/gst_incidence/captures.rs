//! Optional local cross-check. Pin bytes rather than a Git HEAD: unrelated
//! edits outside these inputs (notably other scope tests) are immaterial.
use std::path::Path;
use verum_common::Text;
use verum_source_proof::sha256;

use super::{PRINTED, ROWS, TOMOGRAPHY};

pub(super) fn verify(root: &Path) {
    let read = |relative: &str| -> Text {
        std::fs::read_to_string(root.join(relative))
            .unwrap_or_else(|error| panic!("GST {relative}: {error}"))
            .into()
    };
    let pinned = |relative: &str, expected: &str| {
        let source = read(relative);
        assert_eq!(sha256(source.as_bytes()), expected, "GST {relative}");
        source
    };

    pinned(
        "tests/Incidence.lean",
        "64922581b4f2bbfb694da34d2d6fc5492b347d8e19e757e7b82b4842ab646aef",
    );
    pinned(
        "tools/check_incidence.py",
        "52f00f2e70a24fee3927fee97702066da766e3952171c7e7f43e73e18204229c",
    );
    let tests = read("tests/test_scope_binding.py");
    let (_, scope) = tests
        .split_once("        # Let Lean compare each source table")
        .unwrap();
    let (mutations, _) = scope.split_once("        env = dict(os.environ").unwrap();
    assert_eq!(
        sha256(mutations.as_bytes()),
        "5a25a54d808075f540b2238d51c988ae5f9ad848e4a2efcf02753a1d8d694946"
    );

    let math = pinned(
        "library/ru/math/05-algebra/17-finite-geometries.md",
        "f4ec5cdb2fdfdc8b666e730de24fca2753fdbd0c09fb1e5824334b991f3b1df6",
    );
    let (_, fano) = math.split_once("{#fano}").unwrap();
    let (section, _) = fano.split_once("## §17.4.").unwrap();
    assert_eq!(section.matches(&format!("${PRINTED}$")).count(), 1);
    for (key, [a, b, c]) in ROWS {
        let line = format!(r"L_{key} = \{{{a}, {b}, {c}\}}");
        assert_eq!(section.matches(&line).count(), 1, "L_{key}");
    }
    for (lang, words, a, b) in TOMOGRAPHY {
        let path = format!("library/{lang}/uhm/applied/coherence-cybernetics/fano-fingerprint.md");
        let article = pinned(
            &path,
            match lang {
                "ru" => "34fd843b0b54d23714501e0c76b785cebfa5056a28520e642eec9fdd7fd3e563",
                "en" => "1779dc183148ea4359ac937017e938fe6b30e30af69def5bcccb121fdb498d60",
                _ => panic!("unknown tomography source"),
            },
        );
        assert_eq!(article.matches(&format!("${words}$")).count(), 1);
        assert_eq!(
            article.matches(&format!(r"$\{{p,p+{a},p+{b}\}}$")).count(),
            1
        );
    }
    eprintln!("GST incidence captures and source hashes match 26c7e2af");
}
