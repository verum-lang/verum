import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { computeLineDiff } from '../src/diff.ts';

describe('computeLineDiff', () => {
  it('computes exact added, removed, and surrounding context lines', () => {
    const before = 'fn a() -> Int {\n    1\n}\n';
    const after = 'fn a() -> Int\n    ensures result > 0\n{\n    2\n}\n';
    const diff = computeLineDiff(before, after);
    assert.equal(diff.added, 4);
    assert.equal(diff.removed, 2);
    assert.equal(diff.truncated, false);
    assert.ok(diff.lines.some(l => l.kind === 'add' && l.text.includes('ensures result > 0')));
    assert.ok(diff.lines.some(l => l.kind === 'remove' && l.text.trim() === '1'));
  });

  it('produces zero diff lines for identical sources', () => {
    const src = 'fn id(x: Int) -> Int { x }\n';
    const diff = computeLineDiff(src, src);
    assert.equal(diff.added, 0);
    assert.equal(diff.removed, 0);
    assert.equal(diff.lines.length, 0);
  });
});
