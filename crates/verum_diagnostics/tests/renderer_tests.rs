#![allow(
    dead_code,
    unused_imports,
    unused_variables,
    unused_mut,
    unused_must_use,
    unused_unsafe,
    deprecated,
    unexpected_cfgs,
    unused_comparisons,
    forgetting_copy_types,
    useless_ptr_null_checks,
    unused_assignments
)]
// Unit tests for renderer.rs
//

// Migrated from src/renderer.rs to comply with AGENTS.md test organization.

use verum_diagnostics::{
    DiagnosticBuilder, Span,
    renderer::{RenderConfig, Renderer},
};

#[test]
fn test_render_config() {
    let config = RenderConfig::default();
    assert!(config.colors);
    assert_eq!(config.context_lines, 2);
    assert!(config.show_line_numbers);
}

#[test]
fn test_no_color_config() {
    let config = RenderConfig::no_color();
    assert!(!config.colors);
}

#[test]
fn test_minimal_config() {
    let config = RenderConfig::minimal();
    assert_eq!(config.context_lines, 0);
    assert!(!config.show_source);
}

#[test]
fn test_basic_rendering() {
    let mut renderer = Renderer::new(RenderConfig::no_color());

    let diagnostic = DiagnosticBuilder::error()
        .code("E0308")
        .message("refinement constraint not satisfied")
        .build();

    let output = renderer.render(&diagnostic);
    assert!(output.contains("error<E0308>"));
    assert!(output.contains("refinement constraint not satisfied"));
}

#[test]
fn test_rendering_with_notes() {
    let mut renderer = Renderer::new(RenderConfig::no_color());

    let diagnostic = DiagnosticBuilder::error()
        .message("error message")
        .add_note("this is a note")
        .help("this is a help message")
        .build();

    let output = renderer.render(&diagnostic);
    assert!(output.contains("this is a note"));
    assert!(output.contains("this is a help message"));
}

#[test]
fn test_source_snippet_rendering() {
    let mut renderer = Renderer::new(RenderConfig::no_color());

    // Add test content
    renderer.add_test_content(
        "test.vr",
        "fn main() {\n    let x = -5;\n    divide(10, x)\n}\n",
    );

    let diagnostic = DiagnosticBuilder::error()
        .code("E0312")
        .message("refinement constraint not satisfied")
        .span_label(
            Span::new("test.vr", 3, 16, 17),
            "value `-5` fails constraint `x > 0`",
        )
        .build();

    let output = renderer.render(&diagnostic);
    assert!(output.contains("test.vr:3:16"));
    assert!(output.contains("divide(10, x)"));
    assert!(output.contains("value `-5` fails constraint"));
}

#[test]
fn test_renderer_orders_primary_file_first_deterministically() {
    // Run across several distinct secondary filenames so hash ordering cannot mask bugs.
    for secondary_file in ["alpha.vr", "beta.vr", "zeta.vr", "mod_a.vr", "mod_z.vr"] {
        let mut renderer = Renderer::new(RenderConfig::no_color());
        renderer.add_test_content("primary_target.vr", "fn main() {\n    bad_call();\n}\n");
        renderer.add_test_content(secondary_file, "fn helper() {\n    // secondary\n}\n");

        let diagnostic = DiagnosticBuilder::error()
            .code("E312")
            .message("lifetime error across files")
            .span_label(Span::new("primary_target.vr", 2, 5, 13), "read occurs here")
            .secondary_span(Span::new(secondary_file, 1, 4, 10), "defined here")
            .build();

        let output = renderer.render(&diagnostic);
        let primary_pos = output
            .find("--> primary_target.vr:2:5")
            .expect("primary header present");
        let secondary_pos = output
            .find(&format!("--> {secondary_file}:1:4"))
            .expect("secondary header present");
        assert!(
            primary_pos < secondary_pos,
            "primary file must render before secondary file `{secondary_file}`:\n{output}"
        );
    }
}

#[test]
fn test_renderer_collapses_large_same_file_gap_with_ellipsis() {
    let mut renderer = Renderer::new(RenderConfig {
        context_lines: 2,
        ..RenderConfig::no_color()
    });

    let mut lines = Vec::new();
    for i in 1..=50 {
        lines.push(format!("    let line_{i} = {i};"));
    }
    renderer.add_test_content("loan.vr", &lines.join("\n"));

    let diagnostic = DiagnosticBuilder::error()
        .code("E312")
        .message("cannot establish the lifetime of references stored in `holder` after a possible write")
        .span_label(Span::new("loan.vr", 40, 9, 16), "read occurs here")
        .secondary_span(
            Span::new("loan.vr", 5, 9, 15),
            "this write could replace the stored reference",
        )
        .build();

    let output = renderer.render(&diagnostic);

    // Header must point to the primary label (line 40), not the earlier secondary label (line 5).
    assert!(
        output.contains("--> loan.vr:40:9"),
        "location header must pick primary label:\n{output}"
    );
    // Both distant lines and their annotations must be shown.
    assert!(output.contains("let line_5 = 5;"), "missing write line:\n{output}");
    assert!(output.contains("let line_40 = 40;"), "missing read line:\n{output}");
    assert!(output.contains("this write could replace the stored reference"));
    assert!(output.contains("read occurs here"));
    // Intervening lines far from either label must be collapsed with `...`.
    assert!(
        output.contains("..."),
        "expected `...` ellipsis separator for distant spans:\n{output}"
    );
    assert!(
        !output.contains("let line_20 = 20;"),
        "irrelevant intervening line 20 must be omitted:\n{output}"
    );
}

#[test]
fn test_renderer_keeps_close_labels_contiguous_without_ellipsis() {
    let mut renderer = Renderer::new(RenderConfig {
        context_lines: 2,
        ..RenderConfig::no_color()
    });

    let mut lines = Vec::new();
    for i in 1..=20 {
        lines.push(format!("    let step_{i} = {i};"));
    }
    renderer.add_test_content("close.vr", &lines.join("\n"));

    // Gap between line 5 and line 11 is 5 intervening lines (== 2 * 2 + 1), so do not collapse.
    let diagnostic = DiagnosticBuilder::error()
        .code("E312")
        .message("close spans")
        .span_label(Span::new("close.vr", 11, 9, 16), "read here")
        .secondary_span(Span::new("close.vr", 5, 9, 15), "write here")
        .build();

    let output = renderer.render(&diagnostic);
    assert!(
        !output.contains("..."),
        "close spans within 2*context_lines+1 must not emit `...`:\n{output}"
    );
    assert!(output.contains("let step_8 = 8;"));
}
