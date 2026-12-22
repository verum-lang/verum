import assert from 'node:assert/strict';
import { test } from 'node:test';
import { EditorState } from '@codemirror/state';
import { TabManager } from '../src/tabs.ts';
import { TacticDrafts } from '../src/tactic-drafts.ts';

const item = { name: 'identity', line: 1, kind: 'theorem', proof_profile: 'verum-source-pi-id/1' } as const;

class Field extends EventTarget {
  value = '';
  selectionStart = 0;
  selectionEnd = 0;
  selectionDirection = 'none';
  setSelectionRange(start: number, end: number, direction: string) {
    this.selectionStart = start; this.selectionEnd = end; this.selectionDirection = direction;
  }
}

function field() { return new Field() as unknown as HTMLInputElement; }

test('restores input and selection through an unchanged CodeMirror snapshot without dispatching input', () => {
  const drafts = new TacticDrafts();
  const tabs = new TabManager<EditorState>();
  const state = EditorState.create({ doc: 'identity' });
  const a = tabs.open('a.vr', null, null, true);
  const input = field();
  let live = true;
  drafts.forDocument(a, state.doc, 'source').bind(input, item, 0, () => live);
  input.value = '  exact λ ';
  input.dispatchEvent(new Event('input'));
  input.setSelectionRange(2, 7, 'backward');
  input.dispatchEvent(new Event('select'));
  tabs.stashActive(state.update({ selection: { anchor: 2 } }).state, true);
  live = false;
  const b = tabs.open('b.vr', null, null, true);
  const other = field();
  drafts.forDocument(b, state.doc, 'source').bind(other, item, 0, () => true);
  assert.equal(other.value, '');
  other.value = 'intro';
  other.dispatchEvent(new Event('input'));
  input.value = 'stale'; input.dispatchEvent(new Event('blur'));
  const back = tabs.open('a.vr', null, null);
  const restored = field();
  let inputs = 0;
  restored.addEventListener('input', () => ++inputs);
  drafts.forDocument(back, back.snapshot!.doc, 'source').bind(restored, item, 0, () => true);
  assert.equal(inputs, 0);
  assert.deepEqual([restored.value, restored.selectionStart, restored.selectionEnd, restored.selectionDirection],
    ['  exact λ ', 2, 7, 'backward']);
});

test('suggestions, clearing, duplicate names and changed declarations stay independent', () => {
  const tab = new TabManager().open('a.vr', null, null);
  const page = new TacticDrafts().forDocument(tab, {}, 'source');
  const input = field();
  const remember = page.bind(input, item, 0, () => true);
  input.value = 'intro; exact x'; remember();
  for (const [index, declaration] of [[1, item], [0, { ...item, line: 2 }], [0, { ...item, name: 'other' }],
    [0, { ...item, kind: 'lemma' }], [0, { ...item, proof_profile: null }]] as const) {
    const other = field();
    page.bind(other, declaration, index, () => true);
    assert.equal(other.value, '');
  }
  const restored = field();
  page.bind(restored, item, 0, () => true);
  assert.equal(restored.value, 'intro; exact x');
  restored.value = ''; restored.dispatchEvent(new Event('input'));
  const empty = field();
  page.bind(empty, item, 0, () => true);
  assert.equal(empty.value, '');
});

for (const reason of ['edit', 'reload', 'mode', 'rename', 'close', 'eviction', 'session', 'discard']) {
  test('a new inspector cannot recover a discarded draft after ' + reason, () => {
    const drafts = new TacticDrafts();
    const tabs = new TabManager(2);
    const tab = tabs.open('a.vr', 'identity', 'digest');
    let state = EditorState.create({ doc: 'identity' });
    const input = field();
    const save = drafts.forDocument(tab, state.doc, 'source').bind(input, item, 0, () => true);
    input.value = 'exact x'; save();
    if (reason === 'edit') state = state.update({ changes: { from: 2, insert: 'x' } }).state;
    if (reason === 'reload') state = EditorState.create({ doc: 'identity' });
    if (reason === 'mode') drafts.forDocument(tab, state.doc, 'script');
    if (reason === 'rename') tabs.rename('a.vr', 'renamed.vr');
    if (reason === 'close') tabs.close('a.vr');
    if (reason === 'eviction') { tabs.open('b.vr', '', ''); tabs.open('c.vr', '', ''); }
    if (reason === 'session') drafts.clear();
    if (reason === 'discard') drafts.forget(tab);
    const fresh = field();
    drafts.forDocument(tabs.open(tab.path, 'identity', 'digest'), state.doc, 'source').bind(fresh, item, 0, () => true);
    assert.equal(fresh.value, '');
  });
}
