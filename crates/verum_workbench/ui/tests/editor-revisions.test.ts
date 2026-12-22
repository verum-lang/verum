import assert from 'node:assert/strict';
import test from 'node:test';
import { runInNewContext } from 'node:vm';
import { build } from 'esbuild';
import { NodeFilter, parseHTML } from 'linkedom';
import { offsetAt, positionAt, rangeOffsets, sourcePositions, textEditChanges } from '../src/language.ts';
import { decodeSemanticTokens } from '../src/semantic-tokens.ts';

test('large scripts retain roles after 8192 lexical and semantic tokens', () => {
  const count = 16_000;
  const source = 'fn first(x: Int) -> Int { x }\n'.repeat(count);
  const data = [];
  for (let line = 0; line < count; line++) {
    data.push(line ? 1 : 0, 0, 2, 15, 0, 0, 3, 5, 12, 1);
  }
  const spans = decodeSemanticTokens(source, data);
  assert.equal(spans.length, count);
  const last = spans.at(-1)!;
  assert.equal(source.slice(last.from, last.to), 'first');
  assert.equal(last.from, source.lastIndexOf('first'));
  assert.equal(last.className, 'cm-sem-function cm-sem-mod-declaration');

  const index = sourcePositions(source);
  for (let line = count - 256; line < count; line++) {
    const range = rangeOffsets(source, { start: { line, character: 3 }, end: { line, character: 8 } });
    assert.deepEqual(range, { from: spans[line].from, to: spans[line].to });
    assert.equal(sourcePositions(source), index);
  }
  assert.notEqual(sourcePositions(source + '\n'), index);
});

test('tokens and edits share exact UTF-16 boundaries across mixed line endings', () => {
  const source = 'a😀b\r\nfoo\rbar\n';
  for (const offset of [0, 1, 3, 4, 6, 9, 10, 13, 14]) {
    assert.equal(offsetAt(source, positionAt(source, offset)), offset);
  }
  const data = [
    0, 1, 1, 8, 0, // would split the emoji
    0, 0, 2, 8, 0,
    0, 1, 2, 8, 0, // starts in a surrogate pair
    0, 1, 99, 8, 0, // extends past the line
    1, 0, 3, 12, 1,
    0, 1, 1, 12, 1, // overlaps foo
    1, 0, 3, 12, 1,
  ];
  assert.deepEqual(decodeSemanticTokens(source, data).map(({ from, to }) => source.slice(from, to)), ['😀', 'foo', 'bar']);
  const endpoint = (character: number) => ({ line: 0, character });
  const edit = (n: number) => ({ range: { start: endpoint(1), end: endpoint(n) }, newText: 'x' });
  assert.equal(offsetAt(source, endpoint(999)), 4);
  assert.equal(textEditChanges(source, [edit(999)]), null);
  assert.equal(textEditChanges(source, [edit(2)]), null);
  assert.deepEqual(textEditChanges(source, [edit(3)]), [{ from: 1, to: 3, insert: 'x' }]);
});

// Exercise the production editor and its real CodeMirror extensions. Only
// the transport is replaced, so replies can finish in any order.
async function mountedEditor() {
  const { outputFiles } = await build({
    stdin: {
      contents: `
        import { makeEditor } from './src/editor.ts';
        import { showTooltip, runScopeHandlers } from '@codemirror/view';
        Object.assign(globalThis, { makeEditor, showTooltip, runScopeHandlers });
      `, resolveDir: process.cwd(),
    },
    bundle: true, write: false, target: 'es2022',
    plugins: [{
      name: 'defer-language-replies',
      setup(builder) {
        builder.onResolve({ filter: /^\.\/api$/ }, () => ({ path: 'api', namespace: 'test' }));
        builder.onLoad({ filter: /^api$/, namespace: 'test' }, () => ({ contents: 'export const api = globalThis.request;' }));
      },
    }],
  });
  const { document, window } = parseHTML('<html><head></head><body></body></html>');
  const waiting: Array<ReturnType<typeof Promise.withResolvers>> = [];
  document.hasFocus = () => false;
  document.getSelection = () => null;
  const browser: any = {
    document, NodeFilter, URL,
    navigator: { platform: 'Linux x86_64', languages: ['en'], userAgent: 'Node.js' },
    Event: window.Event, CustomEvent: window.CustomEvent, MutationObserver: window.MutationObserver,
    HTMLElement: window.HTMLElement, Element: window.Element, Node: window.Node,
    addEventListener() {}, removeEventListener() {}, requestAnimationFrame() {}, cancelAnimationFrame() {},
    setTimeout() {}, clearTimeout() {}, setInterval() {}, clearInterval() {},
    request(operation: string, params: { method: string }) {
      assert.equal(operation, 'language.request');
      assert.equal(params.method, 'textDocument/signatureHelp');
      const deferred = Promise.withResolvers();
      waiting.push(deferred);
      return deferred.promise;
    },
  };
  Object.defineProperty(document, 'defaultView', { value: browser });
  runInNewContext(outputFiles[0].text, Object.assign(browser, { window: browser, self: browser }));
  const editor = browser.makeEditor(document.body, 'compute(a, b)', () => {}, () => {});
  const { view } = editor;
  editor.connectLanguage({ revision: () => ({ source: editor.source(), path: 'main.vr' }) });
  const begin = async () => {
    const pending = editor.refreshSignatureHelp();
    await new Promise(resolve => setImmediate(resolve));
    const ticket = waiting.shift();
    assert.ok(ticket);
    return {
      reply(label: string) {
        ticket.resolve({ source_mode: 'source', result: { signatures: [{ label }] } });
        return pending;
      },
      fail() { ticket.reject(new Error('offline')); return pending; },
    };
  };
  return { begin, editor, view, document, browser };
}

test('signature help belongs to a single request, cursor and tab activation', async () => {
  const { begin, editor, view, browser } = await mountedEditor();
  const label = () => view.state.facet(browser.showTooltip).find(Boolean)?.create().dom.textContent;
  const move = (anchor: number) => view.dispatch({ selection: { anchor } });
  try {
    move(8);
    const early = await begin();
    const obsoleteError = await begin();
    await (await begin()).reply('current');
    await early.reply('late');
    await obsoleteError.fail();
    assert.equal(label(), 'current');
    const snapshot = editor.captureSnapshot();
    const beforeMove = await begin();
    move(10);
    move(8);
    await beforeMove.reply('obsolete cursor');
    assert.equal(label(), undefined);
    const beforeSwitch = await begin();
    editor.replace('compute(a, b)');
    editor.restoreSnapshot(snapshot);
    await beforeSwitch.reply('obsolete tab');
    assert.equal(label(), undefined);
    const pending = await begin();
    assert.ok(browser.runScopeHandlers(view, { key: 'Escape', keyCode: 27 }, 'editor'));
    await pending.reply('dismissed');
    assert.equal(label(), undefined);
    const beforeEdit = await begin();
    view.dispatch({ changes: { from: 0, insert: ' ' } });
    view.dispatch({ changes: { from: 0, to: 1 } });
    await beforeEdit.reply('before edit');
    assert.equal(label(), undefined);
    await (await begin()).reply('after edit');
    assert.equal(label(), 'after edit');
  } finally {
    view.destroy();
  }
});

test('edits retire changed roles and inlays while preserving untouched lines', async () => {
  const { editor, view, document } = await mountedEditor();
  try {
    const source = 'first()\nsecond()\nthird()';
    editor.replace(source);
    editor.setSemanticTokens(decodeSemanticTokens(source, [
      0, 0, 5, 12, 1, 1, 0, 6, 12, 1, 1, 0, 5, 12, 1,
    ]));
    editor.setInlayHints([{ offset: 7, label: 'A' }, { offset: 16, label: 'B' }, { offset: 24, label: 'C' }]);
    const visible = (selector: string) => Array.from(document.querySelectorAll(selector), node => node.textContent);
    assert.deepEqual(visible('.cm-sem-function'), ['first', 'second', 'third']);
    assert.deepEqual(visible('.cm-inlay-hint'), ['A', 'B', 'C']);
    view.dispatch({ changes: [{ from: 2, insert: 'x' }, { from: 18, to: 20, insert: 'y' }] });
    assert.deepEqual(visible('.cm-sem-function'), ['second']);
    assert.deepEqual(visible('.cm-inlay-hint'), ['B']);
    view.dispatch({ changes: { from: 10, insert: 'x' } });
    assert.deepEqual(visible('.cm-sem-function'), []);
    assert.deepEqual(visible('.cm-inlay-hint'), []);
  } finally {
    view.destroy();
  }
});
