import test from 'node:test';
import assert from 'node:assert/strict';
import {
  buildCbgrGutterBadges,
  buildCbgrPromotionEdits,
  byteOffsetToUtf16,
  selectRefinementPosition,
  toggleBreakpointLine,
  type CbgrHeatmapReport,
  type CbgrRefEntry,
  type ProofItemView,
} from '../src/debug-view.ts';
import { decodePushEvent, parseSseChunks } from '../src/events.ts';

test('toggleBreakpointLine adds, removes, deduplicates and sorts 1-based lines', () => {
  let lines = toggleBreakpointLine([], 12);
  lines = toggleBreakpointLine(lines, 4);
  lines = toggleBreakpointLine(lines, 0); // ignored
  lines = toggleBreakpointLine(lines, -3); // ignored
  assert.deepEqual(lines, [4, 12]);

  lines = toggleBreakpointLine(lines, 4);
  assert.deepEqual(lines, [12]);
});

test('buildCbgrPromotionEdits promotes only valid promotable Tier-0 refs without corrupting text', () => {
  const source = 'fn sum(a: &List<Int>, b: &mut Int, c: &checked Int) -> Int { 0 }';
  const aStart = source.indexOf('&List');
  const bStart = source.indexOf('&mut');
  const cStart = source.indexOf('&checked');

  const entries: CbgrRefEntry[] = [
    {
      line: 1, column: aStart + 1, end_line: 1, end_column: aStart + 2,
      from_offset: aStart, to_offset: aStart + 1,
      sigil: '&', mutable: false, tier: 0, tier_label: 'Tier 0 · CBGR (~15ns)',
      deref_cost_ns: 15, promotable: true, reason: 'NoEscape', replacement: '&checked ', function: 'sum',
    },
    {
      line: 1, column: bStart + 1, end_line: 1, end_column: bStart + 5,
      from_offset: bStart, to_offset: bStart + 4,
      sigil: '&mut', mutable: true, tier: 0, tier_label: 'Tier 0 · CBGR (~15ns)',
      deref_cost_ns: 15, promotable: true, reason: 'NoEscape', replacement: '&checked mut', function: 'sum',
    },
    {
      line: 1, column: cStart + 1, end_line: 1, end_column: cStart + 9,
      from_offset: cStart, to_offset: cStart + 8,
      sigil: '&checked', mutable: false, tier: 1, tier_label: 'Tier 1 · Checked (0ns)',
      deref_cost_ns: 0, promotable: false, reason: 'Already checked', replacement: null, function: 'sum',
    },
  ];

  const edits = buildCbgrPromotionEdits(source, entries);
  assert.equal(edits.length, 2);
  let out = source;
  for (const edit of [...edits].reverse()) {
    out = out.slice(0, edit.from) + edit.insert + out.slice(edit.to);
  }
  assert.equal(out, 'fn sum(a: &checked List<Int>, b: &checked mut Int, c: &checked Int) -> Int { 0 }');
});

test('byteOffsetToUtf16 handles multi-byte UTF-8 prefixes accurately', () => {
  const source = '// Комментарий\nfn f(x: &Int) {}';
  const utf8Bytes = new TextEncoder().encode(source.slice(0, source.indexOf('&Int'))).length;
  assert.equal(byteOffsetToUtf16(source, utf8Bytes), source.indexOf('&Int'));
});

test('buildCbgrGutterBadges prioritizes promotable Tier-0 over Tier-1 on the same line', () => {
  const report: CbgrHeatmapReport = {
    parsed: true,
    refs: [
      {
        line: 3, column: 10, end_line: 3, end_column: 18, from_offset: 0, to_offset: 8,
        sigil: '&checked', mutable: false, tier: 1, tier_label: 'Tier 1 · Checked (0ns)',
        deref_cost_ns: 0, promotable: false, reason: 'Checked', replacement: null, function: 'f',
      },
      {
        line: 3, column: 25, end_line: 3, end_column: 26, from_offset: 20, to_offset: 21,
        sigil: '&', mutable: false, tier: 0, tier_label: 'Tier 0 · CBGR (~15ns)',
        deref_cost_ns: 15, promotable: true, reason: 'NoEscape', replacement: '&checked ', function: 'f',
      },
    ],
    summary: { total_refs: 2, tier0_count: 1, tier1_count: 1, tier2_count: 0, promotable_count: 1, estimated_saved_ns: 15 },
  };
  const badges = buildCbgrGutterBadges(report);
  assert.equal(badges.length, 1);
  assert.equal(badges[0].line, 3);
  assert.equal(badges[0].promotable, true);
  assert.equal(badges[0].tier, 0);
});

test('decodePushEvent decodes debug_updated SSE frames', () => {
  const raw = 'id: 7\nevent: debug_updated\ndata: {"seq":7,"kind":"debug_updated","status":"stopped"}\n\n';
  const { frames } = parseSseChunks(raw);
  assert.equal(frames.length, 1);
  assert.deepEqual(decodePushEvent(frames[0]), { kind: 'debug_updated', seq: 7, status: 'stopped' });
});

test('selectRefinementPosition prefers exact refinement site over column 0 header', () => {
  const base: ProofItemView = {
    name: 'div_safe',
    kind: 'contract_fn',
    line: 5,
    end_line: 8,
    active: true,
    verify_mode: 'formal',
    proof_mode: null,
    obligations: [],
    honesty_status: 'sound',
    findings: [],
    proof_profile: 'verum-source-finite/1',
    refinement_sites: [{ line: 5, character: 21, label: 'Int{!= 0}' }],
  };
  assert.deepEqual(selectRefinementPosition(base), { line: 4, character: 21 });
  assert.deepEqual(selectRefinementPosition({ ...base, refinement_sites: [] }), { line: 4, character: 0 });
});
