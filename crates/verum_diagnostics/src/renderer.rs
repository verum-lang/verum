//! Pretty-printing and rendering of diagnostics with colors and source context.
//!
//! This module provides beautiful, Rust-like error rendering with:
//! - Color-coded output
//! - Source code snippets with line numbers
//! - Multi-line span support
//! - Gutter decorations
//! - Call chain visualization for context errors

use crate::{Diagnostic, Label, Severity, SpanLabel};
use colored::*;
use std::cmp::{max, min};
use std::fs;
use std::io::{self, Write};
use verum_common::{List, Map, Maybe, Text};

/// Configuration for rendering diagnostics
#[derive(Debug, Clone)]
pub struct RenderConfig {
    /// Enable colored output
    pub colors: bool,
    /// Number of context lines before/after the error
    pub context_lines: usize,
    /// Show line numbers
    pub show_line_numbers: bool,
    /// Maximum line width before truncation
    pub max_line_width: usize,
    /// Show source snippets
    pub show_source: bool,
    /// Show suggested fixes
    pub show_suggestions: bool,
    /// Show documentation URLs
    pub show_doc_urls: bool,
    /// Enable unicode box drawing characters
    pub unicode_output: bool,
    /// Terminal width for wrapping (0 = no wrapping)
    pub terminal_width: usize,
    /// Show file paths as relative paths when possible
    pub relative_paths: bool,
}

impl Default for RenderConfig {
    fn default() -> Self {
        Self {
            colors: true,
            context_lines: 2,
            show_line_numbers: true,
            max_line_width: 120,
            show_source: true,
            show_suggestions: true,
            show_doc_urls: true,
            unicode_output: true,
            terminal_width: 80,
            relative_paths: false,
        }
    }
}

impl RenderConfig {
    /// Create config without colors
    pub fn no_color() -> Self {
        Self {
            colors: false,
            ..Default::default()
        }
    }

    /// Create minimal config (no source, no suggestions)
    pub fn minimal() -> Self {
        Self {
            context_lines: 0,
            show_source: false,
            show_suggestions: false,
            show_doc_urls: false,
            ..Default::default()
        }
    }

    /// Create a config optimized for IDE/LSP output
    pub fn for_ide() -> Self {
        Self {
            colors: false,
            context_lines: 1,
            show_line_numbers: true,
            max_line_width: 200,
            show_source: true,
            show_suggestions: true,
            show_doc_urls: true,
            unicode_output: false,
            terminal_width: 0,
            relative_paths: true,
        }
    }

    /// Create a config for compact terminal output
    pub fn compact() -> Self {
        Self {
            context_lines: 0,
            show_source: true,
            show_suggestions: false,
            show_doc_urls: false,
            ..Default::default()
        }
    }

    /// Create a config for verbose output with more context
    pub fn verbose() -> Self {
        Self {
            context_lines: 4,
            show_source: true,
            show_suggestions: true,
            show_doc_urls: true,
            terminal_width: 100,
            ..Default::default()
        }
    }

    /// Builder: Set terminal width
    pub fn with_terminal_width(mut self, width: usize) -> Self {
        self.terminal_width = width;
        self
    }

    /// Builder: Set relative paths
    pub fn with_relative_paths(mut self, relative: bool) -> Self {
        self.relative_paths = relative;
        self
    }
}

/// Renderer for diagnostics
pub struct Renderer {
    config: RenderConfig,
    /// A known ambiguous snapshot keeps its header but cannot use disk text.
    file_cache: Map<Text, Maybe<List<Text>>>,
}

impl Renderer {
    pub fn new(config: RenderConfig) -> Self {
        Self {
            config,
            file_cache: Map::new(),
        }
    }

    pub fn default() -> Self {
        Self::new(RenderConfig::default())
    }

    /// Read mirror of `RenderConfig.terminal_width`. The renderer
    /// itself doesn't soft-wrap output (terminals already do that
    /// for free); the value is surfaced so callers that pipe
    /// rendered output through their own wrapper (LSP servers
    /// composing into JSON-RPC frames, CI pretty-printers) can
    /// consult the configured stance without re-reading
    /// `RenderConfig`.
    pub fn terminal_width(&self) -> usize {
        self.config.terminal_width
    }

    /// Read mirror of `RenderConfig.relative_paths`. Surfaced for
    /// the same composition reason as `terminal_width()`.
    pub fn relative_paths_enabled(&self) -> bool {
        self.config.relative_paths
    }

    /// Render a diagnostic to a string
    pub fn render(&mut self, diagnostic: &Diagnostic) -> Text {
        let mut output = Text::new();
        self.render_to_string(diagnostic, &mut output);
        output
    }

    /// Render a diagnostic to a writer
    pub fn render_to<W: Write>(
        &mut self,
        diagnostic: &Diagnostic,
        writer: &mut W,
    ) -> io::Result<()> {
        let rendered = self.render(diagnostic);
        write!(writer, "{}", rendered)
    }

    /// Internal rendering to string
    fn render_to_string(&mut self, diagnostic: &Diagnostic, output: &mut Text) {
        // Render header
        self.render_header(diagnostic, output);

        // Render source snippets
        if self.config.show_source {
            self.render_source_snippets(diagnostic, output);
        }

        // Render notes
        for note in diagnostic.notes() {
            self.render_label_line(Severity::Note, note, output);
        }

        // Render help messages
        for help in diagnostic.helps() {
            self.render_label_line(Severity::Help, help, output);
        }

        // Render suggested fixes
        if self.config.show_suggestions {
            self.render_suggested_fixes(diagnostic, output);
        }

        // Render documentation URL
        if self.config.show_doc_urls {
            if let Some(url) = diagnostic.doc_url() {
                output.push_str(&format!(
                    "  {}: for more information, see {}\n",
                    self.colorize("info", Color::Cyan),
                    self.colorize(url, Color::Blue)
                ));
            }
        }

        // Render children
        for child in diagnostic.children() {
            output.push('\n');
            self.render_to_string(child, output);
        }
    }

    /// Render suggested fixes for the diagnostic
    fn render_suggested_fixes(&self, diagnostic: &Diagnostic, output: &mut Text) {
        let fixes = diagnostic.suggested_fixes();
        if fixes.is_empty() {
            return;
        }

        for fix in fixes {
            let applicability = if fix.is_machine_applicable {
                self.colorize("[auto-fix]", Color::Green)
            } else {
                self.colorize("[manual]", Color::Yellow)
            };

            output.push_str(&format!(
                "  {}: {} {}\n",
                self.colorize("suggestion", Color::Cyan),
                fix.message,
                applicability
            ));

            // Show the replacement code if not empty
            if !fix.replacement.is_empty() {
                // Render the replacement with box drawing
                let box_top = if self.config.unicode_output {
                    "    ╭─ replacement"
                } else {
                    "    +-- replacement"
                };
                let box_side = if self.config.unicode_output {
                    "    │ "
                } else {
                    "    | "
                };
                let box_bottom = if self.config.unicode_output {
                    "    ╰─"
                } else {
                    "    +--"
                };

                output.push_str(&self.colorize(box_top, Color::Green));
                output.push('\n');

                for line in fix.replacement.lines() {
                    output.push_str(&self.colorize(box_side, Color::Green));
                    output.push_str(&self.colorize(&line, Color::Green));
                    output.push('\n');
                }

                output.push_str(&self.colorize(box_bottom, Color::Green));
                output.push('\n');
            }
        }
    }

    /// Render the diagnostic header
    fn render_header(&self, diagnostic: &Diagnostic, output: &mut Text) {
        let severity_str = self.format_severity(diagnostic.severity());
        let code_str: Text = if let Some(code) = diagnostic.code() {
            format!("<{}>", code).into()
        } else {
            Text::new()
        };

        output.push_str(&format!(
            "{}{}: {}\n",
            severity_str,
            code_str,
            diagnostic.message()
        ));
    }

    /// Render source snippets with spans
    fn render_source_snippets(&mut self, diagnostic: &Diagnostic, output: &mut Text) {
        let primary_labels = diagnostic.primary_labels();
        let secondary_labels = diagnostic.secondary_labels();

        if primary_labels.is_empty() {
            // Returning silently made "the compiler lost this diagnostic's
            // position" indistinguishable from "this diagnostic needs no
            // position", so the reader was left to search the file by hand.
            // Measured: E400 "Type mismatch" prints `--> file:2:18` for a
            // two-line program and printed NOTHING for a 461-line one.
            //
            // This invents no position — it reports that the producer
            // attached none, which is a defect upstream and now leaves a
            // greppable trace.
            output.push_str("  --> <no source location attached to this diagnostic>\n");
            return;
        }

        // Group labels by file while preserving primary-file-first deterministic order
        // (never depend on hash-map iteration order).
        let mut by_file: Map<Text, List<&SpanLabel>> = Map::new();
        let mut file_order: List<Text> = List::new();
        for label in primary_labels.iter().chain(secondary_labels.iter()) {
            let file = &label.span.file;
            if !by_file.contains_key(file) {
                file_order.push(file.clone());
            }
            by_file
                .entry(file.clone())
                .or_default()
                .push(label);
        }

        // Render each file's snippets in deterministic primary-first order
        for file in file_order {
            if let Some(labels) = by_file.remove(&file) {
                self.render_file_snippet(&file, labels, output);
            }
        }
    }

    /// Render a snippet from a specific file
    fn render_file_snippet(&mut self, file: &str, labels: List<&SpanLabel>, output: &mut Text) {
        // Prefer a primary label for the location header, falling back to the first label.
        let header_label = labels
            .iter()
            .find(|l| l.is_primary)
            .copied()
            .or_else(|| labels.first().copied())
            .unwrap();

        // Honour `config.relative_paths`: when `true`, the file
        // header shows the path relative to the current working
        // directory instead of the full absolute path. Falls back
        // to the original path when relativisation fails (e.g.
        // CWD lookup error or path on a different filesystem
        // mount). Before this wire-up the field was inert — the
        // header always showed the absolute path the diagnostic
        // arrived with.
        let header_path = if self.config.relative_paths {
            self.relativise_path(file)
        } else {
            file.to_string()
        };

        // Always render location header first
        output.push_str(&format!(
            "  {} {}:{}:{}\n",
            self.colorize("-->", Color::Blue),
            header_path,
            header_label.span.line,
            header_label.span.column
        ));

        // Load file content
        let lines_len = match self.load_file(file) {
            Some(lines) => lines.len(),
            None => {
                // File not found - we've already shown the location, just return
                return;
            }
        };

        // Compute contiguous line windows, collapsing large gaps (> 2 * context_lines + 1)
        let windows = self.compute_line_windows(&labels, lines_len);
        if windows.is_empty() {
            return;
        }

        // Calculate gutter width from the largest rendered line number
        let max_rendered_line = windows.last().map(|&(_, end)| end).unwrap_or(1);
        let gutter_width = format!("{}", max_rendered_line).len();

        // Render empty gutter line (location header was already rendered above)
        self.render_gutter(output, gutter_width, None, GutterStyle::Empty);
        output.push('\n');

        // Get lines again (borrow checker) and clone them
        let lines: List<Text> = self.load_file(file).unwrap().clone();

        // Render each contiguous window, separating collapsed gaps with `...`
        for (window_idx, &(start_line, end_line)) in windows.iter().enumerate() {
            if window_idx > 0 {
                self.render_gutter(output, gutter_width, None, GutterStyle::Ellipsis);
                output.push('\n');
            }

            for line_num in start_line..=end_line {
                let line_idx = line_num - 1;
                if line_idx >= lines.len() {
                    break;
                }

                let raw_line = &lines[line_idx];
                // Honour `config.max_line_width`: truncate source
                // lines longer than the limit with an ellipsis. `0`
                // disables truncation. Char-count slicing (not byte
                // slicing) so the truncation never lands inside a
                // UTF-8 codepoint. Before this wire-up the field was
                // inert — long lines rendered to the full width
                // regardless of caller config.
                let line_content_owned: Text;
                let line_content: &str = if self.config.max_line_width > 0
                    && raw_line.chars().count() > self.config.max_line_width
                {
                    let truncated: String = raw_line
                        .chars()
                        .take(self.config.max_line_width.saturating_sub(1))
                        .collect();
                    line_content_owned = Text::from(format!("{truncated}…"));
                    &line_content_owned
                } else {
                    raw_line.as_str()
                };

                // Find labels for this line
                let line_labels: List<_> = labels
                    .iter()
                    .filter(|l| l.span.line == line_num)
                    .copied()
                    .collect();

                // Render line with gutter
                self.render_gutter(output, gutter_width, Some(line_num), GutterStyle::Line);
                output.push_str(line_content);
                output.push('\n');

                // Render underlines and labels
                if !line_labels.is_empty() {
                    self.render_underlines(output, gutter_width, line_content, &line_labels);
                }
            }
        }

        // Render empty gutter line
        self.render_gutter(output, gutter_width, None, GutterStyle::Empty);
        output.push('\n');
    }

    /// Render underlines for labels on a line
    fn render_underlines(
        &self,
        output: &mut Text,
        gutter_width: usize,
        line_content: &str,
        labels: &[&SpanLabel],
    ) {
        for label in labels {
            // Render gutter
            self.render_gutter(output, gutter_width, None, GutterStyle::Annotation);

            // Add spacing to column position
            for (i, ch) in line_content.chars().enumerate() {
                if i + 1 >= label.span.column {
                    break;
                }
                if ch == '\t' {
                    output.push('\t');
                } else {
                    output.push(' ');
                }
            }

            // Render underline
            let length = max(1, label.span.length());
            let underline = if label.is_primary {
                "^".repeat(length)
            } else {
                "-".repeat(length)
            };

            let color = if label.is_primary {
                Color::Red
            } else {
                Color::Blue
            };

            output.push_str(&self.colorize(&underline, color));

            // Add label message if present
            if !label.message.is_empty() {
                output.push_str(&format!(" {}", label.message));
            }

            output.push('\n');
        }
    }

    /// Render the gutter (line numbers and decorations).
    ///
    /// Honours `config.show_line_numbers`: when `false`, the
    /// line-number column is replaced with a single space so the
    /// pipe alignment stays consistent. Useful for terminals
    /// that prefer minimal chrome (e.g. piped output captured by
    /// `pbcopy` for paste into chat). Before this wire-up the
    /// field was inert — line numbers always rendered.
    fn render_gutter(
        &self,
        output: &mut Text,
        width: usize,
        line_num: Option<usize>,
        style: GutterStyle,
    ) {
        match style {
            GutterStyle::Line => {
                if let Some(num) = line_num {
                    if self.config.show_line_numbers {
                        let num_str = format!("{:>width$}", num, width = width);
                        output.push_str(&self.colorize(&num_str, Color::Blue));
                    } else {
                        output.push_str(&" ".repeat(width));
                    }
                    output.push_str(&self.colorize(" │ ", Color::Blue));
                }
            }
            GutterStyle::Empty => {
                let spaces = " ".repeat(width);
                output.push_str(&spaces);
                output.push_str(&self.colorize(" │", Color::Blue));
            }
            GutterStyle::Annotation => {
                let spaces = " ".repeat(width);
                output.push_str(&spaces);
                output.push_str(&self.colorize(" │ ", Color::Blue));
            }
            GutterStyle::Ellipsis => {
                let dots = format!("{:>width$}", "...", width = width);
                output.push_str(&self.colorize(&dots, Color::Blue));
            }
        }
    }

    /// Compute sorted, merged line windows for all labels in a file.
    ///
    /// Adjacent windows or windows separated by a single line (i.e. label gaps
    /// `<= 2 * context_lines + 1`) are merged so `...` is only emitted when it
    /// actually collapses two or more intervening source lines.
    fn compute_line_windows(&self, labels: &[&SpanLabel], max_line: usize) -> List<(usize, usize)> {
        if labels.is_empty() || max_line == 0 {
            return List::new();
        }

        let mut windows: List<(usize, usize)> = labels
            .iter()
            .filter_map(|l| {
                let start_line = l.span.line.max(1);
                if start_line > max_line {
                    return None;
                }
                let end_line = min(
                    l.span.end_line.unwrap_or(l.span.line).max(start_line),
                    max_line,
                );
                let win_start = start_line.saturating_sub(self.config.context_lines).max(1);
                let win_end = min(end_line.saturating_add(self.config.context_lines), max_line);
                Some((win_start, win_end.max(win_start)))
            })
            .collect();

        windows.sort_by_key(|&(start, end)| (start, end));

        let mut merged: List<(usize, usize)> = List::new();
        for (start, end) in windows {
            if let Some(last) = merged.last_mut() {
                // Only split when the gap strictly between label spans exceeds
                // `2 * context_lines + 1` (equivalently, >= 2 lines between
                // expanded windows).
                if start <= last.1.saturating_add(2) {
                    last.1 = max(last.1, end);
                    continue;
                }
            }
            merged.push((start, end));
        }

        merged
    }

    /// Load file content into cache
    fn load_file(&mut self, file: &str) -> Option<&List<Text>> {
        let file_text: Text = file.into();
        if !self.file_cache.contains_key(&file_text) {
            let content = fs::read_to_string(file).ok()?;
            self.set_source(file, Some(&content));
        }
        self.file_cache.get(&file_text)?.as_ref()
    }

    /// Supply the bytes analyzed for this path. None suppresses a snippet if
    /// the path identifies several revisions and the span lost its file ID.
    pub(crate) fn set_source(&mut self, file: &str, content: Maybe<&str>) {
        let lines = content.map(|text| text.lines().map(Text::from).collect());
        self.file_cache.insert(file.into(), lines);
    }

    /// Add test content to cache (for testing)
    pub fn add_test_content(&mut self, file: &str, content: &str) {
        self.set_source(file, Some(content));
    }

    /// Convert an absolute path to one relative to the current
    /// working directory when possible. Returns the original path
    /// unchanged on any failure (CWD lookup error, path lives on
    /// a different mount, path is not a child of CWD). Used to
    /// honour `config.relative_paths` on the file-snippet header.
    fn relativise_path(&self, file: &str) -> String {
        let path = std::path::Path::new(file);
        if !path.is_absolute() {
            return file.to_string();
        }
        match std::env::current_dir() {
            Ok(cwd) => match path.strip_prefix(&cwd) {
                Ok(rel) => rel.display().to_string(),
                Err(_) => file.to_string(),
            },
            Err(_) => file.to_string(),
        }
    }

    /// Format severity with color
    fn format_severity(&self, severity: Severity) -> Text {
        let (text, color) = match severity {
            Severity::Error => ("error", Color::Red),
            Severity::Warning => ("warning", Color::Yellow),
            Severity::Note => ("note", Color::Green),
            Severity::Help => ("help", Color::Cyan),
        };
        self.colorize(text, color)
    }

    /// Render a simple label line (for notes/help)
    fn render_label_line(&self, severity: Severity, label: &Label, output: &mut Text) {
        let prefix = self.format_severity(severity);

        // Check if this is a call chain note (contains special markers)
        if label.message.contains("call chain") || label.message.contains("└─>") {
            // Enhanced rendering for call chains
            self.render_call_chain_note(&label.message, output);
        } else {
            // Standard note rendering
            output.push_str(&format!("  {}: {}\n", prefix, label.message));
        }
    }

    /// Render a call chain note with special formatting
    fn render_call_chain_note(&self, message: &str, output: &mut Text) {
        let lines: List<&str> = message.lines().collect();

        for (i, line) in lines.iter().enumerate() {
            if i == 0 {
                // First line - "call chain requiring 'Context':"
                let prefix = self.colorize("note", Color::Green);
                output.push_str(&format!("  {}: {}\n", prefix, line));
            } else if line.contains("└─>") {
                // Chain continuation with arrow
                let parts: List<&str> = line.split("└─>").collect();
                if parts.len() == 2 {
                    let indent = parts[0];
                    let content = parts[1];

                    // Highlight the arrow
                    output.push_str(indent);
                    output.push_str(&self.colorize("└─>", Color::Blue));

                    // Highlight context requirements in brackets
                    if content.contains("[requires") {
                        let parts: List<&str> = content.splitn(2, "[requires").collect();
                        output.push_str(parts[0]);
                        if parts.len() == 2 {
                            output.push_str(
                                &self.colorize(&format!("[requires{}", parts[1]), Color::Cyan),
                            );
                        }
                    } else {
                        output.push_str(content);
                    }
                    output.push('\n');
                } else {
                    output.push_str(line);
                    output.push('\n');
                }
            } else {
                // Regular continuation line
                output.push_str(line);
                output.push('\n');
            }
        }
    }

    /// Apply color if enabled
    fn colorize(&self, text: &str, color: Color) -> Text {
        if !self.config.colors {
            return text.into();
        }

        match color {
            Color::Red => text.red().bold().to_string().into(),
            Color::Yellow => text.yellow().bold().to_string().into(),
            Color::Green => text.green().to_string().into(),
            Color::Blue => text.blue().bold().to_string().into(),
            Color::Cyan => text.cyan().bold().to_string().into(),
        }
    }
}

/// Color options
#[derive(Debug, Clone, Copy)]
enum Color {
    Red,
    Yellow,
    Green,
    Blue,
    Cyan,
}

/// Gutter rendering styles
#[derive(Debug, Clone, Copy)]
enum GutterStyle {
    /// Regular line with number
    Line,
    /// Empty gutter (no number)
    Empty,
    /// Annotation line (for underlines)
    Annotation,
    /// Ellipsis separator for collapsed line gaps
    Ellipsis,
}

/// Diff-style renderer for showing changes
pub struct DiffRenderer {
    config: RenderConfig,
}

impl DiffRenderer {
    /// Create a new diff renderer
    pub fn new(config: RenderConfig) -> Self {
        Self { config }
    }

    /// Render a before/after diff for a suggested fix
    pub fn render_diff(&self, before: &str, after: &str, context_lines: usize) -> Text {
        let mut output = Text::new();
        let before_lines: List<&str> = before.lines().collect();
        let after_lines: List<&str> = after.lines().collect();

        // Simple line-by-line diff
        let max_len = std::cmp::max(before_lines.len(), after_lines.len());

        for i in 0..max_len {
            let before_line = before_lines.get(i).copied().unwrap_or("");
            let after_line = after_lines.get(i).copied().unwrap_or("");

            if before_line == after_line {
                // Context line
                output.push_str(&format!("  {} | {}\n", i + 1, before_line));
            } else {
                // Changed line
                if !before_line.is_empty() {
                    if self.config.colors {
                        output.push_str(&format!(
                            "{}",
                            format!("- {} | {}\n", i + 1, before_line).red()
                        ));
                    } else {
                        output.push_str(&format!("- {} | {}\n", i + 1, before_line));
                    }
                }
                if !after_line.is_empty() {
                    if self.config.colors {
                        output.push_str(&format!(
                            "{}",
                            format!("+ {} | {}\n", i + 1, after_line).green()
                        ));
                    } else {
                        output.push_str(&format!("+ {} | {}\n", i + 1, after_line));
                    }
                }
            }
        }

        output
    }
}

/// Batch renderer for multiple diagnostics
pub struct BatchRenderer {
    config: RenderConfig,
    renderer: Renderer,
}

impl BatchRenderer {
    /// Create a new batch renderer
    pub fn new(config: RenderConfig) -> Self {
        let renderer = Renderer::new(config.clone());
        Self { config, renderer }
    }

    /// Render multiple diagnostics with a summary
    pub fn render_all(&mut self, diagnostics: &[crate::Diagnostic]) -> Text {
        let mut output = Text::new();
        let mut error_count = 0;
        let mut warning_count = 0;

        for diagnostic in diagnostics {
            output.push_str(&self.renderer.render(diagnostic));
            output.push('\n');

            if diagnostic.is_error() {
                error_count += 1;
            } else if diagnostic.is_warning() {
                warning_count += 1;
            }
        }

        // Add summary
        if error_count > 0 || warning_count > 0 {
            output.push_str(&self.render_summary(error_count, warning_count));
        }

        output
    }

    /// Render a summary line
    fn render_summary(&self, errors: usize, warnings: usize) -> Text {
        let mut parts: List<Text> = List::new();

        if errors > 0 {
            let error_str = format!("{} error{}", errors, if errors == 1 { "" } else { "s" });
            if self.config.colors {
                parts.push(error_str.red().bold().to_string().into());
            } else {
                parts.push(error_str.into());
            }
        }

        if warnings > 0 {
            let warning_str = format!(
                "{} warning{}",
                warnings,
                if warnings == 1 { "" } else { "s" }
            );
            if self.config.colors {
                parts.push(warning_str.yellow().bold().to_string().into());
            } else {
                parts.push(warning_str.into());
            }
        }

        if parts.is_empty() {
            Text::new()
        } else {
            format!(
                "{}: {}\n",
                if self.config.colors {
                    "summary".blue().bold().to_string()
                } else {
                    "summary".to_string()
                },
                parts.join(", ")
            )
            .into()
        }
    }

    /// Render diagnostics grouped by file
    pub fn render_by_file(&mut self, diagnostics: &[crate::Diagnostic]) -> Text {
        let mut by_file: Map<Text, List<&crate::Diagnostic>> = Map::new();

        for diagnostic in diagnostics {
            let file: Text = diagnostic
                .primary_span()
                .map(|s| s.file.clone())
                .unwrap_or_else(|| "<no file>".into());
            by_file.entry(file).or_default().push(diagnostic);
        }

        let mut output = Text::new();

        for (file, file_diagnostics) in by_file {
            // File header
            if self.config.colors {
                output.push_str(&format!("{}\n", file.blue().bold()));
            } else {
                output.push_str(&format!("{}\n", file));
            }
            output.push_str(&"─".repeat(min(file.len(), 60)));
            output.push('\n');

            for diagnostic in file_diagnostics {
                output.push_str(&self.renderer.render(diagnostic));
                output.push('\n');
            }
        }

        output
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn render_config_accessors_mirror_constructed_values() {
        // Pin: `terminal_width()` and `relative_paths_enabled()`
        // accessors expose the configured values to external
        // composition layers (LSP servers, CI pretty-printers).
        // Before the wire-up landed these fields had no public
        // read surface — composers had to re-construct
        // `RenderConfig` to inspect the renderer's stance.
        for &width in &[0usize, 80, 120, 240] {
            for &rel in &[true, false] {
                let renderer = Renderer::new(RenderConfig {
                    terminal_width: width,
                    relative_paths: rel,
                    ..RenderConfig::default()
                });
                assert_eq!(renderer.terminal_width(), width);
                assert_eq!(renderer.relative_paths_enabled(), rel);
            }
        }
    }

    #[test]
    fn show_line_numbers_false_keeps_pipe_alignment() {
        // Pin: `show_line_numbers = false` replaces the line
        // number with whitespace of the same width, preserving
        // the pipe alignment so downstream parsers that key on
        // the " │ " separator still work.
        let cfg = RenderConfig {
            show_line_numbers: false,
            colors: false,
            ..RenderConfig::default()
        };
        let renderer = Renderer::new(cfg);
        let mut output = Text::new();
        renderer.render_gutter(&mut output, 4, Some(42), GutterStyle::Line);
        // Width-4 padding instead of " 42" → four spaces
        // followed by " │ ".
        assert_eq!(output.as_str(), "     │ ");

        // With show_line_numbers = true the same call renders
        // the actual number.
        let cfg_on = RenderConfig {
            show_line_numbers: true,
            colors: false,
            ..RenderConfig::default()
        };
        let renderer_on = Renderer::new(cfg_on);
        let mut output_on = Text::new();
        renderer_on.render_gutter(&mut output_on, 4, Some(42), GutterStyle::Line);
        assert!(
            output_on.as_str().starts_with("  42 │ "),
            "show_line_numbers=true must render the number: {output_on:?}"
        );
    }
}
