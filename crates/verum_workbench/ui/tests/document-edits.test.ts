import { test } from 'node:test';
import assert from 'node:assert/strict';
import { diagnosticsAt, documentEditChanges, workspaceEditChanges, type Diagnostic } from '../src/language.ts';

const range = (line: number, start: number, end: number) => ({
  start: { line, character: start }, end: { line, character: end },
});
const document = { path: 'src/счёт 1.vr', source: '//🙂\r\nold + old' };
const local = 'file:///project/src/' + encodeURIComponent('счёт 1.vr');
const other = 'file:///project/other.vr';
const first = { range: range(1, 0, 3), newText: 'total' };
const last = { range: range(1, 6, 9), newText: 'total' };
const edits = (edit: unknown) => documentEditChanges(document, '/project', edit);

test('one file edit keeps the exact decoded owner, UTF-16 offsets and order', () => {
  assert.deepEqual(edits({ changes: { [local]: [last, first] } }), [
    { from: 6, to: 9, insert: 'total' }, { from: 12, to: 15, insert: 'total' },
  ]);
  assert.deepEqual(documentEditChanges({ ...document, path: 'a.vr' }, 'C:\\work',
    { changes: { 'file:///C:/work/a.vr': [first] } }), [{ from: 6, to: 9, insert: 'total' }]);
});

test('foreign, mixed and unsupported workspace edits cannot become current buffer edits', () => {
  const changes = { [local]: [first] };
  for (const edit of [
    null, {}, { changes: {} }, { changes: null }, { changes: { [local]: null } },
    { changes: { [other]: [first] } }, { changes: { ...changes, [other]: [last] } },
    { changes: { [other]: [last], ...changes } }, { changes, documentChanges: [] },
    { changes, changeAnnotations: {} }, { changes: { [local]: [{ ...first, annotationId: 'review' }] } },
    { changes: { [local]: [first, { ...last, range: range(0, 3, 4) }] } },
    { changes: { [local]: [first, { ...last, range: range(1, 2, 4) }] } },
  ]) assert.equal(edits(edit), null, JSON.stringify(edit));
  for (const uri of [document.path, local + '?v=2', local + '#here', local.replace('project/', 'outside/'),
      local.replace('src/', 'src%2F'), local.replace('file:', 'https:')]) {
    assert.equal(edits({ changes: { [uri]: [first] } }), null, uri);
  }
});

test('the diagnostic context follows the selection even for repeated messages and zero-width findings', () => {
  const messages: Diagnostic[] = [range(1, 0, 3), range(1, 3, 3), range(1, 6, 9), range(2, 0, 3)]
    .map(range => ({ range, message: 'same message' }));
  assert.deepEqual(diagnosticsAt(messages, range(1, 0, 3)), [messages[0]]);
  assert.deepEqual(diagnosticsAt(messages, range(1, 6, 9)), [messages[2]]);
  assert.deepEqual(diagnosticsAt(messages, range(1, 3, 6)), [messages[1]]);
  assert.deepEqual(diagnosticsAt(messages, range(1, 7, 7)), [messages[2]]);
  assert.deepEqual(diagnosticsAt(messages, range(1, 5, 5)), []);
  assert.deepEqual(diagnosticsAt(messages, { start: { line: 1, character: 2 }, end: { line: 2, character: 0 } }),
    messages.slice(0, 3));
});

test('workspaceEditChanges validates multi-file rename edits and rejects escapes', () => {
  const valid = workspaceEditChanges('/project', {
    changes: { [other]: [last], [local]: [first] },
  });
  assert.deepEqual(valid, [
    { path: 'other.vr', edits: [last] },
    { path: 'src/счёт 1.vr', edits: [first] },
  ]);
  assert.equal(workspaceEditChanges('/project', {
    changes: { [local]: [first], 'file:///outside/x.vr': [last] },
  }), null);
  assert.equal(workspaceEditChanges('/project', {
    changes: { [local + '?v=2']: [first] },
  }), null);
});
