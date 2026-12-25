//! T1640: documentation reports source intent separately from proof evidence.
//! The actual generator runs in a child process so its project cwd is isolated.

use super::{execute, parse_documentation};
use crate::config::Manifest;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

const CASE_ENV: &str = "VERUM_T1640_DOC_CASE";
const CHILD_TEST: &str = "commands::doc::verification_evidence::isolated_generator_case";

const ANNOTATED: &str = r#"
@verify(runtime)
public fn runtime_only() ensures false {}

@verify(static)
public fn static_only() ensures false {}

@verify(formal)
public fn false_postcondition() ensures false {}

@verify(proof)
public fn proof_requested() ensures true {}

@verify(certified)
public fn certificate_requested() ensures true {}

@verify(runtime, formal)
public fn multiple_strategies() {}

@verify([runtime, formal])
public fn strategy_list() {}

@verify(thorugh)
public fn unknown_strategy() {}

@proven("<script>forged receipt</script>")
public fn asserted_proof() ensures false {}

public fn unannotated() {}
"#;

const FALLBACK: &str = r#"
/// Verified: the author's unsupported claim.
pub fn prose_claim() {}

/// @verify(certified)
pub fn comment_strategy() {}

// An incomplete declaration forces the existing source fallback.
pub fn unfinished(
"#;

#[test]
fn annotations_describe_intent_without_claiming_a_proof() {
    child_case("annotations");
}

#[test]
fn fallback_comments_cannot_create_a_proven_badge() {
    child_case("fallback");
}

#[test]
fn generated_index_explains_the_evidence_boundary() {
    child_case("index");
}

#[test]
fn all_three_formats_follow_the_same_source_index() {
    child_case("formats");
}

fn child_case(case: &str) {
    let output = Command::new(std::env::current_exe().expect("test executable"))
        .args(["--exact", CHILD_TEST, "--nocapture"])
        .env(CASE_ENV, case)
        .output()
        .expect("spawn isolated generator test");
    assert!(
        output.status.success(),
        "case {case} failed:\nstdout:\n{}\nstderr:\n{}",
        std::str::from_utf8(&output.stdout).unwrap_or("non-UTF-8 stdout"),
        std::str::from_utf8(&output.stderr).unwrap_or("non-UTF-8 stderr"),
    );
    assert!(
        std::str::from_utf8(&output.stdout)
            .unwrap_or_default()
            .contains("1 passed"),
        "child must actually execute the generator test"
    );
}

#[test]
fn isolated_generator_case() {
    let Ok(case) = std::env::var(CASE_ENV) else {
        return;
    };
    let project = TempDir::new().expect("temporary documentation project");
    std::env::set_current_dir(project.path()).unwrap();
    std::fs::create_dir("src").unwrap();
    std::fs::write(
        Manifest::MANIFEST_FILENAME,
        "[cog]\nname = \"evidence-docs\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    if case == "formats" {
        check_formats();
        return;
    }
    let source = if case == "fallback" {
        FALLBACK
    } else {
        ANNOTATED
    };
    let source_path = Path::new("src/sample.vr");
    let parsed = parse_documentation(source);
    if case == "fallback" {
        assert!(parsed.is_err(), "the fallback control must fail parsing");
    } else {
        assert_eq!(parsed.expect("valid annotated functions").items.len(), 10);
    }
    std::fs::write(source_path, source).unwrap();
    let result = execute(false, false, true, "html");
    if case == "fallback" {
        let err = result.expect_err("partial API output must not pass CI");
        assert!(err.to_string().contains("Incomplete documentation"));
    } else {
        result.expect("generate actual project documentation");
    }
    let html = std::fs::read_to_string("target/doc/sample.html").unwrap();
    let index = std::fs::read_to_string("target/doc/index.html").unwrap();

    match case.as_str() {
        "annotations" => {
            for (name, annotation) in [
                ("runtime_only", "@verify(runtime)"),
                ("static_only", "@verify(static)"),
                ("false_postcondition", "@verify(formal)"),
                ("proof_requested", "@verify(proof)"),
                ("certificate_requested", "@verify(certified)"),
                ("multiple_strategies", "@verify(runtime, formal)"),
                ("strategy_list", "@verify([runtime, formal])"),
                ("unknown_strategy", "@verify(thorugh)"),
                (
                    "asserted_proof",
                    "@proven(&quot;&lt;script&gt;forged receipt&lt;/script&gt;&quot;)",
                ),
            ] {
                let section = function_section(&html, name);
                assert!(
                    section.contains(&format!("<code>{annotation}</code>")),
                    "{name} must retain the declared annotation, including its strategy: {section}",
                );
                assert!(section.contains("Declared verification:"));
                assert_unverified(section);
            }
            let ordinary = function_section(&html, "unannotated");
            assert_unverified(ordinary);
            assert!(!ordinary.contains("Declared verification:"));
            assert!(
                !html.contains("<script>"),
                "annotations must remain escaped"
            );
        }
        "fallback" => {
            assert!(index.contains("Incomplete"));
            assert!(html.contains("Parsing failed"));
            assert!(!html.contains("id=\"unfinished\""));
            assert_unverified(function_section(&html, "prose_claim"));
            assert_unverified(function_section(&html, "comment_strategy"));
            assert!(html.contains("the author&#x27;s unsupported claim."));
            assert!(html.contains("@verify(certified)"));
            assert!(execute(false, false, true, "markdown").is_err());
            assert!(read("sample.md").contains("Parsing failed"));
            assert!(execute(false, false, true, "json").is_err());
            let page = json("sample.json");
            assert_eq!(page["partial"], true);
            assert_eq!(page["proof_evaluated"], false);
            assert_eq!(page["items"].as_array().unwrap().len(), 2);
            assert!(!page["issues"].as_array().unwrap().is_empty());
        }
        "index" => {
            assert!(index.contains("Source annotations describe requested checks"));
            assert!(index.contains("Proof evidence is not evaluated"));
            assert!(!index.contains("Proven (0ns)"));
            assert!(!index.contains("Runtime checked"));
        }
        _ => panic!("unknown generator case: {case}"),
    }
}

fn function_section<'a>(html: &'a str, name: &str) -> &'a str {
    let heading = format!("<h2 id=\"{name}\">{name}</h2>");
    html.split("<div class=\"function-doc\">")
        .find(|section| section.contains(&heading))
        .unwrap_or_else(|| panic!("generated function section absent: {name}"))
}

fn assert_unverified(section: &str) {
    assert!(
        section.contains("<span class=\"badge badge-unverified\">Unverified</span>"),
        "source-only documentation cannot claim a checked result: {section}",
    );
    assert!(!section.contains("badge-proven"));
    assert!(section.contains("Proof evidence was not evaluated for this documentation."));
}

fn read(path: &str) -> verum_common::Text {
    std::fs::read_to_string(Path::new("target/doc").join(path))
        .unwrap()
        .into()
}

fn json(path: &str) -> serde_json::Value {
    serde_json::from_str(&read(path)).unwrap()
}

fn check_formats() {
    const SOURCE: &str = r#"//! Module **overview**.
///
/// A point.
public type Point is {
    /// Horizontal component.
    public coord: Int,
    private secretField: Int,
};

/// A public constant.
public const LIMIT: Int = 4;

/// Read [the component](#Point.coord) up to [`LIMIT`].
///
/// 1. Check the bound.
/// 2. **Return** the input.
///
/// @param value The input.
public fn measure(value: Int) -> Int { value }

/// [Invisible diagnostic](#notPresent)
private fn hidden() {}
"#;

    std::fs::create_dir_all("src/dir #/nested").unwrap();
    std::fs::write("src/dir #/nested/example.vr", SOURCE).unwrap();
    std::fs::write("src/index.vr", "public fn entry() {}").unwrap();
    assert!(execute(false, false, true, "yaml").is_err());
    assert!(!Path::new("target/doc/index.html").exists());

    execute(false, false, true, "markdown").unwrap();
    assert!(!Path::new("target/doc/index.html").exists());
    assert!(read("index.md").contains("](dir%20%23/nested/example.md)"));
    let md = read("dir #/nested/example.md");
    for expected in [
        "[Verum API](../../index.md)",
        "<a name=\"Point.coord\"></a>",
        "<a name=\"LIMIT\"></a>",
        "](#Point.coord)",
        "](#LIMIT)",
        "## LIMIT",
        "## measure",
        "measure(value: Int) -> Int",
    ] {
        assert!(md.contains(expected), "missing {expected} in {md}");
    }

    execute(false, false, true, "json").unwrap();
    let index = json("index.json");
    assert_eq!(index["modules"][0]["href"], "dir%20%23/nested/example.json");
    assert_eq!(index["modules"][0]["declarations"], 4);
    let summary = &index["modules"][0];
    assert_eq!(summary["coverage"]["public_declarations"], 4);
    assert_eq!(summary["coverage"]["described"], 4);
    assert_eq!(summary["coverage"]["named_parameters"], 1);
    assert_eq!(summary["coverage"]["documented_parameters"], 1);
    assert_eq!(
        summary["source_blake3"],
        blake3::hash(SOURCE.as_bytes()).to_hex().as_str()
    );
    assert_eq!(index["modules"][1]["href"], "index.vr.json");
    assert_eq!(json("index.vr.json")["issues"][0]["code"], "DOC001");
    let page = json("dir #/nested/example.json");
    assert_eq!(page["proof_evaluated"], false);
    assert_eq!(page["partial"], false);
    assert_eq!(page["items"][1]["key"], "Point.coord");
    assert_eq!(page["items"][2]["kind"], "constant");
    let function = &page["items"][3];
    assert_eq!(function["name"], "measure");
    assert_eq!(function["params"][0], "value");
    assert_eq!(
        function["location"]["byte_start"],
        SOURCE.find("measure(").unwrap()
    );
    assert!(function["markdown"].as_str().unwrap().contains("#LIMIT"));

    execute(false, false, true, "html").unwrap();
    let index = read("index.html");
    assert!(index.contains("href=\"dir%20%23/nested/example.html\""));
    assert!(index.contains("href=\"index.vr.html\""));
    let page = read("dir #/nested/example.html");
    for expected in [
        "href=\"../../styles.css\"",
        "href=\"../../index.html\"",
        "id=\"Point.coord\"",
        "<strong>overview</strong>",
        "<ol>",
        "<strong>Return</strong>",
        "<a href=\"#LIMIT\"><code>LIMIT</code></a>",
        "measure(value: Int) -&gt; Int",
    ] {
        assert!(page.contains(expected), "missing {expected} in {page}");
    }
    for output in [md, page, read("dir #/nested/example.json")] {
        for forbidden in [
            "hidden",
            "secretField",
            "notPresent",
            "1.5ns",
            "PatternKind",
            "CBGR Cost",
        ] {
            assert!(
                !output.contains(forbidden),
                "unexpected {forbidden} in {output}"
            );
        }
    }
    execute(false, true, true, "html").unwrap();
    let private = std::fs::read_to_string("target/doc-private/dir #/nested/example.html").unwrap();
    assert!(private.contains("id=\"hidden\""));
    assert!(private.contains("id=\"Point.secretField\""));
    assert!(private.contains("DOC002"));
    assert!(!read("dir #/nested/example.html").contains("id=\"hidden\""));
    execute(false, true, true, "json").unwrap();
    execute(false, false, true, "md").unwrap();
    assert!(!read("dir #/nested/example.json").contains("secretField"));
    assert!(!read("dir #/nested/example.html").contains("id=\"hidden\""));
}

#[test]
fn public_anchors_and_visible_summary_coverage_are_stable_in_private_output() {
    let source = r#"/// Read [the length](#Buffer.len).
public type Buffer is { private len: Int };
implement Buffer {
    /// ```verum
    /// [ignored](#missing)
    /// ```
    public fn len(&self) -> Int { self.len }
}
"#;
    for private in [false, true] {
        let page = super::collect_page(Path::new("buffer.vr"), source, private).unwrap();
        assert!(!page.partial);
        let json = serde_json::to_value(&page).unwrap();
        assert_eq!(json["coverage"]["public_declarations"], 2);
        assert_eq!(json["coverage"]["described"], 1);
        assert_eq!(json["issues"][0]["code"], "DOC001");
        let method = page.items.iter().find(|d| d.kind == "method").unwrap();
        assert_eq!(method.anchor, "Buffer.len");
        let html = super::html_page(&page, "").unwrap();
        let markdown = super::markdown_page(&page, "").unwrap();
        assert!(html.contains("href=\"#Buffer.len\""));
        assert!(markdown.contains("](#Buffer.len)"));
        assert_eq!(html.contains("id=\"Buffer.len-private-field\""), private);
    }
}

#[test]
fn markdown_destinations_are_checked_after_reference_resolution() {
    use super::{Format, prose};
    let source = r#"[read](https://example.org/docs) [go](#Known) [bad](#absent)
[no](javascript:alert) [cmd](command:run) [fake](https://user@example.com/)
[scheme](//example.org) [local](file:///etc/file) [ref][other]
![diagram](https://img.example.org/track)
<em onclick="bad()">not HTML</em>

[other]: data:text/html,bad

<script>alert(1)</script>
"#;
    let anchors = ["Known"].into_iter().collect();
    let rendered = prose(source, &anchors, Format::Html, 2).unwrap();
    assert!(rendered.contains("href=\"https://example.org/docs\""));
    assert!(rendered.contains("href=\"#Known\""));
    assert_eq!(rendered.as_str().matches("href=").count(), 2, "{rendered}");
    assert!(rendered.contains("diagram"));
    assert!(rendered.contains("&lt;script&gt;"));
    for prohibited in [
        "<img",
        "<script",
        "<em onclick",
        "javascript:",
        "command:",
        "data:text",
        "img.example.org",
        "user@example.com",
    ] {
        assert!(!rendered.contains(prohibited), "{rendered}");
    }
    let markdown = prose(source, &anchors, Format::Markdown, 2).unwrap();
    assert!(!markdown.contains("img.example.org"));
    assert!(!markdown.contains("javascript:"));
    let round_trip = comrak::markdown_to_html(&markdown, &comrak::Options::default());
    assert!(!round_trip.contains("<img"), "{round_trip}");
}

#[test]
fn recovery_does_not_publish_names_from_comments_or_strings() {
    let p = super::collect_page(
        Path::new("src/sample.vr"),
        r#"
public fn valid() {}
/*
pub fn from_comment() {}
*/
private fn stray() {
    let text = "pub fn from_text() {}";
"#,
        false,
    )
    .unwrap();
    assert!(p.partial);
    assert_eq!(p.items.len(), 1);
    assert_eq!(p.items[0].name, "valid");
}
