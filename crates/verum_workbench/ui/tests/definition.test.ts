import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { runInNewContext } from 'node:vm';
import { build } from 'esbuild';
import { NodeFilter, parseHTML } from 'linkedom';
import { definitionPath, definitionPeek, definitionSpan, definitionTargets } from '../src/definition.ts';
import { libraryPath } from '../src/library-source.ts';

const sdk = 'verum-stdlib://' + 'a'.repeat(64) + '/core/';
const typeUri = sdk + 'math/round.vr', fnUri = sdk + 'math/ceil.vr';
const range = (line: number, from: number, to: number) => ({ start: { line, character: from }, end: { line, character: to } });
const type = { uri: typeUri, range: range(1, 5, 17) };
const fn = { uri: fnUri, range: range(0, 3, 7) };
const sources = new Map([[typeUri, '// 🧠\ntype RoundingMode is Even | Up;'], [fnUri, 'fn ceil() -> Int { 1 }']]);
const settle = () => new Promise(resolve => setImmediate(resolve));

test('only exact SDK references become virtual tabs, with identity intact', () => {
  const unicode = sdk + 'math/%CE%A9.vr';
  assert.equal(libraryPath(unicode), 'core/math/Ω.vr');
  assert.equal(definitionPath(unicode, ''), unicode);
  assert.notEqual(definitionPath(typeUri, '/project'), definitionPath(typeUri.replace('aaaa', 'bbbb'), '/project'));
  assert.equal(definitionPath('file:///project/main.vr', '/project'), 'main.vr');
  for (const uri of [sdk + '../evil.vr', sdk + '%2E./evil.vr', sdk + 'evil%2fchild.vr',
    sdk + 'a\\b.vr', sdk + '%5cb.vr', sdk + 'x.vr?q=x.vr', sdk + 'x.vr#y.vr', sdk + 'x.vr\n',
    sdk + 'bad%80.vr', sdk + '/x.vr', sdk + '%00.vr', sdk + 'foo.txt', sdk + 'a/./x.vr',
    fnUri.replace('aaaa', 'aaa'), fnUri.replace('://', '://user@'), fnUri.replace('/core', ':80/core'),
    'https://site/main.vr', 'file:///project2/main.vr', 'command:run']) {
    assert.equal(definitionPath(uri, '/project'), null, uri);
  }
});

test('location links choose the precise identifier, preserving order and UTF-16 boundaries', () => {
  const link = { targetUri: fnUri, targetSelectionRange: fn.range, targetRange: range(0, 0, 23) };
  assert.deepEqual(definitionTargets([link, link]), [fn]);
  assert.deepEqual(definitionTargets([type, fn, type]), [type, fn]);
  assert.deepEqual(definitionTargets(null), []);
  assert.deepEqual(definitionTargets([{ uri: fnUri, range: range(1, 3, 2) }]), []);
  assert.deepEqual(definitionSpan('x\r\n🧠abcd', range(1, 2, 6)), { from: 5, to: 9 });
  assert.throws(() => definitionSpan('🧠abc', range(0, 1, 3)));
  assert.throws(() => definitionSpan('abc', range(0, 1, 4)));
});

test('Peek follows the keyboard selection, discards late documentation, and never imports untrusted HTML or URLs', async () => {
  const { document, window } = parseHTML('<html><body></body></html>');
  const first = Promise.withResolvers<unknown>();
  const opened: string[] = [];
  const { panel, dispose } = definitionPeek(document, [type, fn], {
    root: '/project',
    read: async path => ({ path, source: sources.get(path)! }),
    documentation: async ({ path }) => path === typeUri ? first.promise : {
      kind: 'markdown',
      value: '**Rounding**\n\n`ceil` <script>alert()</script> [invoke](command:run) [file](file:///x) '
        + '![remote](https://x.invalid/pixel) [spoof](https://example.org@evil.invalid/) [docs](https://verum-lang.org/)',
    },
    open: location => opened.push(location.uri),
  });
  document.body.append(panel);
  const options = panel.querySelectorAll('.definition-choices button');
  const key = (i: number, key: string) => options[i].dispatchEvent(Object.assign(new window.Event('keydown'), { key }));
  await settle();
  assert.equal(panel.querySelector('mark')?.textContent, 'RoundingMode');
  key(0, 'ArrowDown');
  await settle();
  first.resolve('late'); await settle();
  assert.equal(options[1].getAttribute('aria-pressed'), 'true');
  assert.equal(panel.querySelector('mark')?.textContent, 'ceil');
  assert.equal(panel.querySelector('strong')?.textContent, 'Rounding');
  assert.equal(panel.querySelector('img,script,iframe,style,svg'), null);
  assert.deepEqual([...panel.querySelectorAll('a')].map(a => a.getAttribute('href')), ['https://verum-lang.org/']);
  key(1, 'Enter');
  assert.deepEqual(opened, [fnUri]);
  key(1, 'Home'); dispose(); await settle();
  assert.equal(panel.querySelector('mark'), null);
});

test('a missing source or out-of-range response does not open a nearby declaration', async () => {
  const { document } = parseHTML('<html><body></body></html>');
  for (const value of ['short', null]) {
    const peek = definitionPeek(document, [type], {
      root: '', read: async path => {
        if (value === null) throw Error('SDK unavailable');
        return { path, source: value };
      },
      documentation: async () => assert.fail('invalid range'),
      open: () => assert.fail('wrong target'),
    });
    await settle();
    assert.ok(peek.panel.querySelector('button')?.disabled);
    assert.equal(peek.panel.querySelector('pre'), null);
    assert.ok(peek.panel.querySelector('[role="status"]')?.textContent);
    peek.dispose();
  }
});

// Mount the real editor, tabs, command dispatch and revision history. Only the
// transport and browser layout are supplied by the test.
async function studioFixture() {
  const { outputFiles } = await build({
    stdin: {
      loader: 'ts', resolveDir: process.cwd() + '/src',
      contents: readFileSync('src/main.ts', 'utf8') + `
        Object.assign(globalThis, { editor, commandRegistry, openFile, loadDocument, languageRevision, dirty, traverseNavigation });
      `,
    },
    write: false, bundle: true, target: 'es2022', loader: { '.css': 'empty' },
    plugins: [{
      name: 'language-fixture',
      setup(builder) {
        builder.onResolve({ filter: /^\.\/api$/ }, () => ({ path: 'api', namespace: 'test' }));
        builder.onLoad({ filter: /^api$/, namespace: 'test' }, () => ({ contents: `
          export const api = globalThis.request, isConnected = () => true, initialToken = '',
            invalidateSession = () => {}, onSessionChange = () => {}, connectSession = () => {}, openEventStream = () => {};
        ` }));
      },
    }],
  });
  return (platform: string) => {
    const { document, window } = parseHTML(readFileSync('index.html', 'utf8'));
    for (const select of document.querySelectorAll('select')) {
      Object.defineProperty(select, 'value', { value: select.value, writable: true });
      select.add = select.append;
    }
    document.hasFocus = () => false;
    document.getSelection = () => null;
    const requests: any[] = [];
    const responses = new Map<string, unknown>();
    const browser: any = {
      crypto, TextEncoder, document, NodeFilter, URL, URLSearchParams, location: new URL('http://localhost/'),
      navigator: { platform, languages: ['en'], userAgent: 'Node.js' }, localStorage: { getItem: () => null, setItem() {} },
      Event: window.Event, CustomEvent: window.CustomEvent, MutationObserver: window.MutationObserver,
      Element: window.Element, HTMLElement: window.HTMLElement, Node: window.Node, HTMLButtonElement: window.HTMLButtonElement,
      addEventListener: window.addEventListener.bind(window), removeEventListener: window.removeEventListener.bind(window),
      matchMedia: () => ({ matches: false, addEventListener() {}, removeEventListener() {}, addListener() {}, removeListener() {} }),
      ResizeObserver: class { observe() {} disconnect() {} },
      requestAnimationFrame() {}, cancelAnimationFrame() {}, setTimeout() {}, clearTimeout() {}, setInterval() {}, clearInterval() {},
      async request(method: string, args: any) {
        requests.push({method, args});
        if (responses.has(args.method || method)) return responses.get(args.method || method);
        if (method === 'language.source') return { uri: args.uri, languageId: 'verum', text: sources.get(args.uri) };
        if (method !== 'language.request') throw Error('Unexpected operation: ' + method);
        const result = args.method === 'textDocument/definition' ? (args.path === typeUri ? fn : type) : null;
        return { result, source_mode: 'source', version: 1, source_hash: 'v1' };
      },
    };
    Object.defineProperty(document, 'defaultView', { value: browser });
    runInNewContext(outputFiles[0].text, Object.assign(browser, { window: browser, self: browser }));
    browser.editor.view.focus = () => {};
    browser.loadDocument('main.vr', 'RoundingMode', 'hash');
    const modal = document.querySelector('#dialog')!;
    modal.showModal = () => { modal.open = true; };
    modal.close = value => {
      modal.open = false; modal.returnValue = value;
      modal.dispatchEvent(new window.Event('close'));
    };
    return { ...browser, requests, responses, modal };
  };
}

const mounted = studioFixture();

test('Studio opens immutable SDK tabs, follows further definitions, and restores the precise unsaved workspace selection', async () => {
  const mount = await mounted;
  for (const platform of ['MacIntel', 'Linux x86_64']) {
    const { document, editor, requests, commandRegistry, traverseNavigation, languageRevision, dirty, Event } = mount(platform);
    const command = (id: string) => commandRegistry.commands.find(c => c.id === id);
    const { view } = editor;
    try {
      assert.equal(command('editor.definition').shortcut, 'F12');
      assert.equal(command('editor.peekDefinition').shortcut, 'Alt+F12');
      assert.equal(command('editor.implementation').shortcut, 'Alt+Shift+F12');
      view.dispatch({ changes: { from: 0, insert: '🧠 ' }, selection: { anchor: 8, head: 3 } });
      view.scrollDOM.scrollTop = 123; view.scrollDOM.scrollLeft = 19;
      assert.equal(dirty(), true);
      view.posAtCoords = () => 7;
      const click = new Event('click', { bubbles: true, cancelable: true });
      Object.assign(click, { button: 0, ctrlKey: platform !== 'MacIntel', metaKey: platform === 'MacIntel', altKey: false, shiftKey: false });
      view.contentDOM.querySelector('.cm-line').dispatchEvent(click);
      await settle(); await settle();
      assert.equal(languageRevision().path, typeUri, document.querySelector('#notice-text')?.textContent);
      assert.equal(requests.find(r => r.args.method === 'textDocument/definition')?.args.position.character, 7);
      assert.equal(editor.source(), sources.get(typeUri));
      assert.equal(view.state.readOnly, true);
      assert.equal(view.contentDOM.getAttribute('aria-readonly'), 'true');
      assert.equal(dirty(), false);
      for (const id of ['save', 'reload-source', 'run', 'debug-run', 'check', 'prove']) assert.equal(document.getElementById(id).disabled, true, id);
      for (const id of ['editor.format','editor.rename','workspace.rename','workspace.delete','debug.start']) assert.equal(command(id).enabled(), false, id);
      view.dispatch({ changes: { from: 0, insert: 'corruption' } });
      assert.equal(editor.source(), sources.get(typeUri));
      await command('editor.definition').run();
      assert.equal(languageRevision().path, fnUri);
      assert.equal(view.state.sliceDoc(view.state.selection.main.from, view.state.selection.main.to), 'ceil');
      assert.ok(requests.every(r => r.method.startsWith('language.')));
      for (const { method, args } of requests) if (method === 'language.request' && args.path === typeUri) {
        assert.ok(!('source' in args) && !('source_mode' in args));
      }
      await traverseNavigation(-1); await traverseNavigation(-1);
      assert.equal(languageRevision().path, 'main.vr');
      assert.equal(view.state.readOnly, false);
      assert.equal(editor.source(), '🧠 RoundingMode');
      assert.equal(editor.selection().anchor, 8);
      assert.equal(editor.selection().head, 3);
      assert.equal(view.scrollDOM.scrollTop, 123);
      assert.equal(view.scrollDOM.scrollLeft, 19);
      assert.equal(dirty(), true);
      await traverseNavigation(1);
      assert.equal(languageRevision().path, typeUri);
      assert.equal(requests.filter(r => r.method === 'language.source').length, 2);
    } finally { view.destroy(); }
  }
});

test('navigation cannot arrive after an intervening cursor move or a mismatched SDK response', async () => {
  const mount = await mounted;
  const { editor, responses, languageRevision, document } = mount('Linux x86_64');
  const { view } = editor;
  try {
    const first = Promise.withResolvers<unknown>();
    responses.set('textDocument/definition', first.promise);
    const stale = editor.definition();
    await settle();
    view.dispatch({ selection: { anchor: 1 } });
    view.dispatch({ selection: { anchor: 0 } });
    first.resolve({ source_mode: 'source', result: type });
    await stale;
    assert.equal(languageRevision().path, 'main.vr');
    responses.delete('textDocument/definition');
    const second = Promise.withResolvers<unknown>();
    responses.set('language.source', second.promise);
    const loading = editor.definition();
    await settle();
    view.dispatch({ selection: { anchor: 2 } });
    second.resolve({ uri: typeUri, languageId: 'verum', text: sources.get(typeUri) });
    await loading;
    assert.equal(languageRevision().path, 'main.vr');
    responses.set('language.source', { uri: fnUri, languageId: 'verum', text: sources.get(typeUri) });
    await editor.definition();
    assert.match(document.querySelector('#notice-text').textContent, /different standard library source/);
    assert.equal(languageRevision().path, 'main.vr');
    assert.equal(document.getElementById('navigate-back').disabled, true);
  } finally { view.destroy(); }
});

test('Peek borrows a closed workspace source without registering a persistent editor hover', async () => {
  const mount = await mounted;
  const { editor, requests, responses, modal, languageRevision, document } = mount('Linux x86_64');
  try {
    document.getElementById('workspace-root').dataset.root = '/project';
    const path = 'dependency.vr', source = 'public fn answer() -> Int { 42 }';
    responses.set('textDocument/definition', {
      source_mode: 'source', result: { uri: 'file:///project/dependency.vr', range: range(0, 10, 16) },
    });
    responses.set('document.read', { path, source, hash: 'disk' });
    const peek = editor.peekDefinition();
    await settle();
    assert.equal(modal.querySelector('mark').textContent, 'answer');
    const reads = requests.filter(r => r.method === 'language.request' && r.args.path === path);
    assert.equal(reads.length, 1);
    assert.equal(reads[0].args.method, 'peek');
    assert.equal(reads[0].args.source, source);
    assert.equal(reads[0].args.position.character, 10);
    modal.close('cancel'); await peek;
    assert.equal(languageRevision().path, 'main.vr');
    assert.equal(document.getElementById('navigate-back').disabled, true);
  } finally { editor.view.destroy(); }
});

test('Peek cancellation does not record a jump, and a multi-target definition opens only the chosen result', async () => {
  const mount = await mounted;
  const { editor, requests, responses, modal, languageRevision, document } = mount('Linux x86_64');
  try {
    const peek = editor.peekDefinition();
    await settle();
    assert.equal(modal.open, true);
    assert.equal(modal.querySelector('mark').textContent, 'RoundingMode');
    assert.ok(requests.some(r => r.args.path === typeUri && r.args.method === 'textDocument/hover'));
    assert.ok(!requests.some(r => r.args.path === typeUri && r.args.method === 'peek'));
    modal.close('cancel'); await peek;
    assert.equal(languageRevision().path, 'main.vr');
    assert.equal(document.getElementById('navigate-back').disabled, true);
    responses.set('textDocument/definition', { source_mode: 'source', result: [type, fn, type] });
    const lookup = editor.definition();
    await settle();
    assert.equal(modal.querySelectorAll('.definition-choices button').length, 2);
    assert.equal(languageRevision().path, 'main.vr');
    modal.querySelectorAll('.definition-choices button')[1].click();
    await settle();
    modal.querySelector('.definition-peek > .button').click();
    await lookup;
    assert.equal(languageRevision().path, fnUri);
    assert.equal(requests.filter(({ args }) => args.uri === fnUri).length, 1);
  } finally { editor.view.destroy(); }
});
