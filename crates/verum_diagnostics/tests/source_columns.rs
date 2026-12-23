//! Source coordinates round-trip independently of terminal glyph widths.
use verum_diagnostics::{
    DiagnosticBuilder, List, Span, Text,
    emitter::{Emitter, EmitterConfig, OutputFormat},
    renderer::{RenderConfig, Renderer},
};

fn render(line: &str, span: Span, limit: usize) -> Text {
    let mut renderer = Renderer::new(RenderConfig {
        max_line_width: limit,
        ..RenderConfig::no_color()
    });
    renderer.add_test_content("probe.vr", line);
    let diagnostic = DiagnosticBuilder::error()
        .message("problem")
        .span_label(span, "")
        .build();
    renderer.render(&diagnostic)
}

#[test]
fn prefix_and_mark_use_whole_terminal_graphemes() {
    for (prefix, displayed, cells) in [
        ("\t", "    ", 4),
        ("Жизнь", "Жизнь", 5),
        ("漢字", "漢字", 4),
        ("🙂", "🙂", 2),
        ("e\u{301}", "e\u{301}", 1),
        ("👩‍💻", "👩‍💻", 2),
        ("漢\tЖ", "漢  Ж", 5),
    ] {
        let column = prefix.chars().count() + 1;
        let rendered = render(
            &format!("{prefix}a漢👩‍💻e\u{301}z"),
            Span::new("probe.vr", 1, column, column + 7),
            120,
        );
        assert!(
            rendered.contains(&format!("probe.vr:1:{column}")),
            "{rendered}"
        );
        assert!(
            rendered.contains(&format!("1 │ {displayed}a漢👩‍💻e\u{301}z")),
            "{rendered}"
        );
        assert!(
            rendered.contains(&format!("  │ {}^^^^^^\n", " ".repeat(cells))),
            "{rendered}"
        );
    }
}

#[test]
fn multiline_highlights_stop_at_the_exclusive_endpoint() {
    let rendered = render(
        "α call(\n漢字\n);\nnext",
        Span::new_multiline("probe.vr", 1, 3, 3, 2),
        120,
    );
    assert!(
        rendered.contains("1 │ α call(\n  │   ^^^^^\n2 │ 漢字\n  │ ^^^^\n3 │ );\n  │ ^\n"),
        "{rendered}"
    );
    let rendered = render(
        "abc\nnext",
        Span::new_multiline("probe.vr", 1, 2, 2, 1),
        120,
    );
    assert_eq!(rendered.matches('^').count(), 2, "{rendered}");
    let point = render("漢", Span::new("probe.vr", 1, 2, 2), 0);
    assert!(point.contains("  │   ^\n"), "{point}");
}

#[test]
fn clipped_excerpt_keeps_the_call_and_never_marks_the_ellipsis() {
    let source = format!("{}call(){}", "👩‍💻".repeat(40), "z".repeat(60));
    let rendered = render(&source, Span::new("probe.vr", 1, 121, 127), 20);
    let row = rendered
        .as_str()
        .lines()
        .find(|line| line.starts_with("1 │ "))
        .unwrap();
    let excerpt = row.strip_prefix("1 │ ").unwrap();
    assert!(
        excerpt.starts_with('…') && excerpt.ends_with('…'),
        "{rendered}"
    );
    let (prefix, _) = excerpt.split_once("call()").unwrap();
    let visible = prefix.strip_prefix('…').unwrap();
    assert_eq!(visible, "👩‍💻".repeat(visible.matches("👩‍💻").count()));
    let before = 1 + 2 * visible.matches("👩‍💻").count();
    assert!(
        rendered.contains(&format!("  │ {}^^^^^^\n", " ".repeat(before))),
        "{rendered}"
    );
    assert!(unicode_width::UnicodeWidthStr::width(excerpt) <= 20);
}

#[test]
fn machine_coordinates_are_unclipped_one_based_scalar_columns() {
    let diagnostic = DiagnosticBuilder::error()
        .code("E434")
        .message("unavailable operation")
        .span_label(Span::new_multiline("probe.vr", 1, 121, 3, 2), "call")
        .secondary_span(Span::new("probe.vr", 2, 1, 3), "argument")
        .build();
    for format in [OutputFormat::Json, OutputFormat::JsonCompact] {
        let mut emitter = Emitter::new(EmitterConfig {
            format,
            ..EmitterConfig::json()
        });
        emitter.set_source_snapshot(
            "probe.vr",
            Some(&format!("{}call(\n漢字\n);", "👩‍💻".repeat(40))),
        );
        let mut bytes = List::<u8>::new();
        emitter.emit(&diagnostic, &mut bytes).unwrap();
        let json: serde_json::Value = serde_json::from_slice(bytes.as_slice()).unwrap();
        assert_eq!(json["code"], "E434");
        assert_eq!(
            json["spans"][0]["location"],
            serde_json::json!({
                "file":"probe.vr", "line":1, "column":121, "length":0, "end_line":3, "end_column":2
            })
        );
        assert_eq!(
            json["spans"][1]["location"],
            serde_json::json!({
                "file":"probe.vr", "line":2, "column":1, "length":2, "end_line":2, "end_column":3
            })
        );
    }
}
