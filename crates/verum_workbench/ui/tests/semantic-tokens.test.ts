import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import {
  decodeInlayHints,
  decodeSemanticTokens,
  documentRange,
  indexFoldingRanges,
  formatSignatureParts,
} from '../src/semantic-tokens.ts';

describe('Studio inlay hints', () => {
  it('requests the actual EOF in UTF-16, including the empty final line', () => {
    for (const [source, line, character] of [
      ['', 0, 0], ['α🙂', 0, 3], ['abc\n', 1, 0], ['a\r\nβ\rc😀', 2, 3], ['\r\n\n', 2, 0],
    ] as const) {
      assert.deepEqual(documentRange(source), { start: { line: 0, character: 0 }, end: { line, character } });
    }
  });

  it('keeps hints near the end of a large source and ignores invalid ranges without clamping', () => {
    const lines = 10_000;
    const source = 'α🙂\r\n'.repeat(lines - 1) + 'α🙂';
    const hints = Array.from({ length: lines }, (_, line) => ({ position: { line, character: 3 }, label: String(line) }));
    const position = { line: lines - 1, character: 3 };
    const badges = decodeInlayHints(source, [
      null, {}, { label: 'no position' }, { position, label: [null] }, { position, label: ['invalid part'] },
      { position: { line: 0, character: 2 }, label: 'surrogate' },
      { position: { line: 0, character: 4 }, label: 'beyond first line' },
      { position: { line: lines, character: 0 }, label: 'beyond document' },
      ...hints,
      { position, label: [{ value: '0' }, { value: 'ns' }], paddingLeft: true, tooltip: { value: 'explanation' } },
    ]);
    assert.equal(badges.length, lines + 1);
    assert.equal(badges[0].offset, 3);
    assert.equal(badges[lines - 1].offset, source.length);
    assert.equal(badges[lines - 1].label, '9999');
    assert.deepEqual(badges.at(-1), {
      offset: source.length, label: '0ns', paddingLeft: true, paddingRight: false, tooltip: 'explanation',
    });
    assert.deepEqual(decodeInlayHints(source, null), []);
  });
});

describe('Studio Wave 3 semantic tokens, folding, and signatureHelp helpers', () => {
  it('decodes LSP delta-encoded semantic tokens with Verum &checked/&unsafe/deprecated modifiers', () => {
    const src = 'fn compute(x: &checked Int, y: &unsafe Int) -> Int {\n    old_fn(x)\n}\n';
    // Token 1: line 0, col 3, len 7 ("compute"), type 12 (function), mod bit 0 (declaration)
    // Token 2: line 0, col 11, len 1 ("x"), type 7 (parameter), mod bit 11 (checked = 2048)
    // Token 3: line 0, col 28, len 1 ("y"), type 7 (parameter), mod bit 10 (unsafe = 1024)
    // Token 4: line 1, col 4, len 6 ("old_fn"), type 12 (function), mod bit 4 (deprecated = 16)
    const data = [
      0, 3, 7, 12, 1 << 0,
      0, 8, 1, 7, 1 << 11,
      0, 17, 1, 7, 1 << 10,
      1, 4, 6, 12, 1 << 4,
    ];
    const spans = decodeSemanticTokens(src, data);
    assert.equal(spans.length, 4);
    assert.equal(src.slice(spans[0].from, spans[0].to), 'compute');
    assert.match(spans[0].className, /cm-sem-function/);
    assert.match(spans[0].className, /cm-sem-mod-declaration/);

    assert.equal(src.slice(spans[1].from, spans[1].to), 'x');
    assert.match(spans[1].className, /cm-sem-parameter/);
    assert.match(spans[1].className, /cm-sem-mod-checked/);

    assert.equal(src.slice(spans[2].from, spans[2].to), 'y');
    assert.match(spans[2].className, /cm-sem-mod-unsafe/);

    assert.equal(src.slice(spans[3].from, spans[3].to), 'old_fn');
    assert.match(spans[3].className, /cm-sem-mod-deprecated/);
  });

  it('indexes LSP 0-based folding ranges into 1-based line lookup keeping widest span', () => {
    const map = indexFoldingRanges([
      { startLine: 0, endLine: 4 },
      { startLine: 0, endLine: 8 },
      { startLine: 5, endLine: 5 }, // degenerate single-line ignored
    ]);
    assert.equal(map.get(1), 9);
    assert.equal(map.has(6), false);
  });

  it('highlights activeParameter for both tuple and string parameter labels', () => {
    const tupleParts = formatSignatureParts(
      {
        label: 'fn add(a: Int, b: Int) -> Int',
        parameters: [
          { label: [7, 13], documentation: 'First operand' },
          { label: [15, 21], documentation: { value: 'Second operand' } },
        ],
      },
      1,
    );
    assert.equal(tupleParts.before, 'fn add(a: Int, ');
    assert.equal(tupleParts.active, 'b: Int');
    assert.equal(tupleParts.after, ') -> Int');
    assert.equal(tupleParts.paramDoc, 'Second operand');

    const strParts = formatSignatureParts(
      {
        label: 'fn clamp(val: Float, lo: Float, hi: Float) -> Float',
        parameters: [{ label: 'val: Float' }, { label: 'lo: Float' }],
      },
      0,
    );
    assert.equal(strParts.active, 'val: Float');
  });
});
