//! Source columns count Unicode scalar values. Terminal columns count cells.
//! Keep this conversion local to the human renderer.
use crate::{Span, Text};
use std::ops::Range;
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

/// Each grapheme occupies one indivisible source and display interval.
/// Expand tabs relative to the source, independently of the gutter width.
fn cells(line: &str) -> impl Iterator<Item = (&str, Range<usize>, Range<usize>)> {
    let (mut scalar, mut cell) = (0, 0);
    line.graphemes(true).map(move |glyph| {
        let width = if glyph == "\t" {
            4 - cell % 4
        } else {
            glyph.width()
        };
        let source = scalar..scalar + glyph.chars().count();
        let display = cell..cell + width;
        scalar = source.end;
        cell = display.end;
        (glyph, source, display)
    })
}

pub(super) fn marker(line: &str, number: usize, span: &Span) -> Range<usize> {
    let first = if number == span.line {
        span.column.saturating_sub(1)
    } else {
        0
    };
    let last = if number == span.end_line() {
        span.end_column.saturating_sub(1)
    } else {
        usize::MAX
    };
    let mut mark = 0..0;
    for (_, source, display) in cells(line) {
        if source.start >= last.max(first) {
            break;
        }
        if source.end <= first {
            mark.start = display.end;
        }
        if source.start < last {
            mark.end = display.end;
        }
    }
    mark
}

pub(super) struct Window {
    pub text: Text,
    pub visible: Range<usize>,
}

impl Window {
    /// Keep the labelled expression visible on a long line. The mapped
    /// interval excludes both ellipses and never splits a grapheme.
    pub fn new(line: &str, max_width: usize, mark: Range<usize>) -> Self {
        let limit = if max_width == 0 {
            usize::MAX
        } else {
            max_width
        };
        let mut text = Text::new();
        let mut visible = 0..0;
        let mut glyphs = cells(line).peekable();
        if mark.end.max(mark.start) >= limit {
            let context = (limit / 4).min(limit.saturating_sub(mark.len().saturating_add(2)));
            let skip = mark.start.saturating_sub(context);
            while let Some((_, _, display)) = glyphs.next_if(|(_, _, display)| display.end <= skip)
            {
                visible.start = display.end;
            }
        }
        let prefix = usize::from(visible.start > 0);
        if prefix != 0 {
            text.push('…');
        }
        visible.end = visible.start;
        while let Some((glyph, _, display)) = glyphs.next() {
            let used = prefix + (display.end - visible.start);
            if used > limit || (used == limit && glyphs.peek().is_some()) {
                text.push('…');
                break;
            }
            if glyph == "\t" {
                text.push_str(&" ".repeat(display.len()));
            } else {
                text.push_str(glyph);
            }
            visible.end = display.end;
        }
        Self { text, visible }
    }

    pub fn position(&self, column: usize) -> usize {
        usize::from(self.visible.start > 0) + column.saturating_sub(self.visible.start)
    }
}
