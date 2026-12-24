// node e2e/diagnostics.mjs /path/to/verum /path/to/chrome-headless-shell [--local-ui]
// Default exercises the installed CLI's embedded UI. --local-ui serves only
// the local distribution and its fonts against the same live Studio host.
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { connectBrowser, studioAddress } from './studio-session.mjs';

const [binary, browser, mode] = process.argv.slice(2);
assert.ok(binary && browser && (!mode || mode === '--local-ui'), 'Pass Verum CLI and Chromium executable paths, optionally --local-ui');

// Combine the Studio server E605 case and the LSP Unicode dependency fixture.
// The first two diagnostic lines deliberately share a line number in different files.
const missing = 'provide Missing = () in {}';
const requirements = [
  'context KnownService {}',
  'fn first() using [/* Я🙂 */ UnknownService] {}',
  'fn second() using [UnknownService] {}',
  'fn identity(x: Int) -> Int { x }',
];
const source = 'mount dependency.Broken;\nfn bad() {' + missing + '}\nfn main(value: Broken) -> Int { value.value }\n' + requirements.join('\n');
const dependency = '// distinct dependency revision\npublic type Broken is { public value: /* Ω🙂 */ MissingType };';
const root = await mkdtemp(join(tmpdir(), 'verum-diagnostics-'));
const workspace = join(root, 'project');
const children = [];

// Explicit development mode only. No API responses are intercepted.
async function useLocalAssets({rpc, sessionId, events}, origin) {
  const assets = new Map();
  for (const [path, name] of [['/', 'index.html'], ['/app.js', 'app.js'], ['/app.css', 'app.css']]) {
    assets.set(origin + path, await readFile(new URL('../dist/' + name, import.meta.url), 'base64'));
  }
  // The installed CLI may predate a font change. Serve these local files at
  // request time. Keep checking the live host for the three bundle routes.
  const fonts = new Map();
  for (const name of ['GolosText.woff2', 'Manrope.woff2', 'JetBrainsMono-Regular.woff2']) {
    fonts.set(origin + '/fonts/' + name, await readFile(new URL('../fonts/' + name, import.meta.url), 'base64'));
  }
  events.set('Fetch.requestPaused', async ({requestId, request, responseStatusCode}) => {
    if (fonts.has(request.url)) {
      assert.equal(request.method, 'GET');
      return rpc('Fetch.fulfillRequest', {
        requestId, responseCode: 200, body: fonts.get(request.url),
        responseHeaders: [{name: 'Content-Type', value: 'font/woff2'}],
      }, sessionId);
    }
    const body = assets.get(request.url);
    assert.ok(body && request.method === 'GET', 'unexpected asset request ' + request.url);
    assert.equal(responseStatusCode, 200, 'the packaged server must provide ' + request.url);
    await rpc('Fetch.fulfillRequest', {requestId, responseCode: responseStatusCode, body}, sessionId);
  });
  await rpc('Fetch.enable', {patterns: [
    ...[...assets.keys()].map(urlPattern => ({urlPattern, requestStage:'Response'})),
    ...[...fonts.keys()].map(urlPattern => ({urlPattern, requestStage:'Request'})),
  ]}, sessionId);
}

try {
  await mkdir(workspace);
  const data = join(root, 'studio-data');
  await mkdir(data);
  await writeFile(join(workspace, 'experiment.vr'), source);
  await writeFile(join(workspace, 'dependency.vr'), dependency);
  // A full page of saved warnings precedes the rejected file.
  await writeFile(join(workspace, 'notes.vr'), '// TODO review\n'.repeat(61) + 'fn noted() {}\n');
  await writeFile(join(workspace, 'unparsed.vr'), 'fn broken( -> {');
  const studio = spawn(resolve(binary), ['studio', workspace], {
    stdio:['ignore','pipe','inherit'], env:{...process.env, VERUM_STUDIO_DATA_HOME:data},
  });
  children.push(studio);
  const {url} = await studioAddress(studio);
  const chrome = spawn(resolve(browser), [
    '--headless', '--remote-debugging-pipe', '--no-first-run', '--disable-background-networking',
    '--disable-gpu-shader-disk-cache', '--disk-cache-size=1', '--user-data-dir=' + join(root, 'profile'),
  ], {stdio:['ignore','ignore','inherit','pipe','pipe']});
  children.push(chrome);
  const browserSession = await connectBrowser(chrome);
  const {rpc, sessionId, evaluate, wait} = browserSession;
  await rpc('Page.enable', {}, sessionId);
  if (mode) await useLocalAssets(browserSession, url.origin);

  // Observe the actual host's replies. Capture clipboard writes in the isolated
  // page so this test never alters the developer's desktop clipboard.
  await rpc('Page.addScriptToEvaluateOnNewDocument', {source: [
    "localStorage.setItem('verum.studio.language', 'en');",
    "window.writes = []; window.analyses = []; window.explanations = []; window.editRequests = []; window.inlayRequests = [];",
    "Object.defineProperty(navigator, 'clipboard', {value:{async writeText(value) { writes.push(value); }}});",
    "const send = window.fetch.bind(window);",
    "window.fetch = async (url, options) => {",
    "  const request = options?.body && new URL(url, location.href).pathname === '/api' ? JSON.parse(options.body) : null;",
    "  if (request?.method === 'diagnostic.explain') explanations.push(request.params.code);",
    "  if (request?.method === 'language.request' && ['textDocument/codeAction','textDocument/rename'].includes(request.params.method)) editRequests.push(request.params);",
    "  const response = await send(url, options);",
    "  if (request?.method === 'language.request' && request.params.method === 'textDocument/inlayHint') {",
    "    const {result, error} = await response.clone().json();",
    "    inlayRequests.push({range:request.params.range, hash:result?.source_hash, error});",
    "  }",
    "  if (request?.method === 'language.request' && request.params.method === 'textDocument/semanticTokens/full' && !window.releaseTokens) {",
    "    await new Promise(resolve => { window.releaseTokens = resolve; });",
    "  }",
    "  if (window.holdAction && request?.params?.method === 'textDocument/codeAction') {",
    "    await new Promise(resolve => { window.releaseAction = resolve; });",
    "  }",
    "  if (request?.method === 'language.request' && request.params.method === 'analyze') {",
    "    const snapshot = (await response.clone().json()).result?.result;",
    "    if (snapshot) analyses.push({snapshot, source:request.params.source, path:request.params.path});",
    "  }",
    "  if (request?.method === 'workspace.lint') {",
    "    window.savedLint = (await response.clone().json()).result;",
    "    if (window.holdLint) await new Promise(resolve => { window.releaseLint = resolve; });",
    "  }",
    "  return response;",
    "};",
    "window.byId = id => document.getElementById(id);",
    "window.findings = () => [...byId('diagnostics-list').children].filter(row => !row.hidden && row.querySelector('.diagnostic-finding'));",
    "window.filter = text => { const input = byId('diagnostic-query'); input.value = text; input.dispatchEvent(new Event('input')); };",
    "window.copyButton = row => row.querySelector('button[data-tooltip=\"Copy diagnostic\"]');",
    "window.actionsButton = row => row.querySelector('button[data-tooltip=\"Quick fix / Code actions\"]');",
    "window.editor = () => document.querySelector('.cm-content');",
  ].join('\n')}, sessionId);
  await rpc('Page.navigate', {url:url.href}, sessionId);
  await wait("document.querySelector('.cm-content') && window.byId && !byId('app').inert");
  await wait(`['Manrope', 'Golos Text', 'JetBrains Mono'].every(name =>
    Array.from(document.fonts).some(face => face.family.replaceAll('"', '') === name && face.status === 'loaded'))`);
  await wait("analyses.some(item => item.path === 'experiment.vr') && findings().length > 0", 60000);
  const first = await evaluate("analyses.find(item => item.path === 'experiment.vr')");
  assert.equal(first.source, source);
  assert.ok(first.snapshot.project_revision);
  await wait('inlayRequests.length > 0 && window.releaseTokens');
  const hints = await evaluate('inlayRequests[0]');
  assert.ok(first.snapshot.declarations.some(item => item.name === 'identity'));
  const cards = "byId('architecture-content').querySelectorAll('.declaration-heading')";
  console.log('Initial hidden declaration cards', await evaluate(cards + '.length'), 'inlay request', hints);
  assert.equal(hints.error, undefined);
  assert.equal(hints.hash, first.snapshot.source_hash);
  const lines = source.split('\n');
  assert.deepEqual(hints.range, {start:{line:0, character:0}, end:{line:lines.length - 1, character:lines.at(-1).length}});
  assert.equal(await evaluate(cards + '.length'), 0);
  const toggleArchitecture = async () => {
    await evaluate("byId('architecture-toggle').click()");
    await wait("!byId('project-content').hasAttribute('aria-busy')");
  };
  await toggleArchitecture();
  assert.deepEqual(await evaluate("[..." + cards + "].map(header => header.querySelector('.declaration-name').textContent)"),
    first.snapshot.declarations.map(item => item.name));
  await evaluate("window.identityButton = [..." + cards + "].map(header => header.querySelector('.declaration-name')).find(button => button.textContent === 'identity')");
  await toggleArchitecture();
  await toggleArchitecture();
  assert.equal(await evaluate('identityButton.isConnected'), true, 'reuse unchanged declaration view');
  await evaluate('identityButton.click()');
  await wait("byId('architecture').hidden && getSelection().toString() === 'identity'");
  const resize = width => rpc('Emulation.setDeviceMetricsOverride',
    {width, height: 900, deviceScaleFactor: 1, mobile: false}, sessionId);
  const visibleSource = "Array.from(editor().querySelectorAll('.cm-line'), line => line.textContent)";
  const beforeWrap = await evaluate(visibleSource);
  const cursor = await evaluate("byId('cursor-position').textContent");
  await resize(320);
  await wait("byId('app').dataset.layout === 'mobile'");
  await evaluate("document.querySelector('.mobile-nav [data-pane=editor]').click()");
  await wait("editor().offsetWidth > 0 && getComputedStyle(editor()).whiteSpace === 'break-spaces'");
  await wait("document.querySelector('.cm-scroller').scrollWidth <= document.querySelector('.cm-scroller').clientWidth + 1");
  assert.deepEqual(await evaluate(visibleSource), beforeWrap);
  assert.equal(await evaluate("byId('cursor-position').textContent"), cursor);
  assert.equal(await evaluate("byId('dirty-marker').hidden"), true);
  await resize(1440);
  await wait("byId('app').dataset.layout === 'desktop' && getComputedStyle(editor()).whiteSpace === 'pre'");
  assert.deepEqual(await evaluate(visibleSource), beforeWrap);
  assert.equal(await evaluate("byId('cursor-position').textContent"), cursor);
  const describe = d => [d.code, d.range.start.line + 1, d.message.split('\n')[0]];
  console.log('Initial diagnostics', first.snapshot.diagnostics.map(describe),
    first.snapshot.dependency_diagnostics.map(item => describe(item.diagnostic)));
  const local = first.snapshot.diagnostics.find(d => d.code === 'E605' && d.message.includes('Missing'));
  assert.ok(local && local.severity === 1, 'Expected E605 for Missing');
  const foreign = first.snapshot.dependency_diagnostics.find(item => item.diagnostic.message.includes('MissingType'));
  assert.ok(foreign?.uri.endsWith('/dependency.vr'));
  assert.equal(foreign.diagnostic.severity, 1);
  assert.equal(local.range.start.character, source.split('\n')[1].indexOf(missing));
  assert.equal(foreign.diagnostic.range.start.character, dependency.split('\n')[1].indexOf('MissingType'));

  await evaluate("byId('language-status').click()");
  await wait("!byId('diagnostics-panel').hidden && !byId('diagnostic-filters').hidden");
  await evaluate("filter('E605 Missing'); window.localRow = findings()[0]");
  assert.equal(await evaluate('findings().length'), 1);
  assert.equal(await evaluate("localRow.querySelector('.diagnostic-message').textContent"), local.message);
  const total = first.snapshot.diagnostics.length + first.snapshot.dependency_diagnostics.length;
  assert.equal(await evaluate("byId('diagnostics-count').textContent"), '1/' + total);
  await evaluate("window.level = value => { const select = byId('diagnostic-level'); select.value = value; select.dispatchEvent(new Event('change')); }; level('2')");
  assert.equal(await evaluate('findings().length'), 0);
  assert.equal(await evaluate("byId('diagnostic-copy-visible').disabled"), true);
  await evaluate("level('1')");
  assert.ok(await evaluate("findings()[0] === localRow"));
  await evaluate("copyButton(localRow).click()");
  await wait('writes.length === 1');
  const report = await evaluate('writes[0]');
  assert.ok(report.startsWith('Error E605 · experiment.vr:2:' + (local.range.start.character + 1) + '\n' + local.message), report);
  assert.ok(report.includes('while checking function') && report.includes('bad'), report);
  assert.ok(!report.includes(source) && !report.includes(workspace));

  await evaluate("filter(''); byId('diagnostic-copy-visible').focus()");
  assert.equal(await evaluate('document.activeElement.id'), 'diagnostic-copy-visible');
  async function enter() {
    for (const type of ['keyDown', 'keyUp']) {
      await rpc('Input.dispatchKeyEvent', {type, key:'Enter', code:'Enter', windowsVirtualKeyCode:13, text: type === 'keyDown' ? '\r' : ''}, sessionId);
    }
  }
  await enter();
  await wait('writes.length === 2');
  const groupReport = await evaluate('writes[1]');
  assert.ok(groupReport.includes(report) && groupReport.includes(foreign.diagnostic.message));
  assert.ok(groupReport.indexOf(report) < groupReport.indexOf(foreign.diagnostic.message));
  assert.ok(!groupReport.includes(workspace) && !groupReport.includes(source));
  await evaluate("filter('E605 Missing \"checking while\"')");
  assert.equal(await evaluate('findings().length'), 0);
  await evaluate("filter('Missing \"while checking function\" E605'); byId('diagnostic-query').focus()");
  assert.ok(await evaluate("findings().length === 1 && findings()[0] === localRow"));
  await enter();
  await wait("editor().contains(document.activeElement) && getSelection().toString() === " + JSON.stringify(missing));
  async function next() {
    await evaluate("editor().focus()");
    for (const type of ['keyDown','keyUp']) {
      await rpc('Input.dispatchKeyEvent', {type, key:'F8', code:'F8', windowsVirtualKeyCode:119}, sessionId);
    }
    return evaluate("getSelection().toString()");
  }
  assert.equal(await next(), missing);
  await wait("document.querySelector('.cm-verum-diagnostic .diagnostic-code-button')");
  await key('Escape', 'Escape', 27);
  await wait("!document.querySelector('.cm-verum-diagnostic .diagnostic-code-button')");
  await key('F8', 'F8', 119, 8);
  await wait("document.querySelector('.cm-verum-diagnostic .diagnostic-code-button')");
  assert.equal(await evaluate("getSelection().toString()"), missing);
  await evaluate("window.oldTooltip = document.querySelector('.cm-verum-diagnostic .diagnostic-code-button')");
  assert.equal(await evaluate("oldTooltip.textContent"), 'E605');
  await evaluate("filter('dependency.vr MissingType'); window.foreignRow = findings()[0]");
  assert.equal(await evaluate('findings().length'), 1);
  assert.equal(await evaluate("foreignRow.querySelector('.diagnostic-message').textContent"), foreign.diagnostic.message);
  assert.ok(await evaluate("actionsButton(localRow).getAttribute('aria-label').includes('Missing')"));
  assert.equal(await evaluate("actionsButton(foreignRow)"), null);
  await evaluate("copyButton(foreignRow).click()");
  await wait('writes.length === 3');
  const dependencyReport = await evaluate('writes[2]');
  assert.ok(groupReport.includes(dependencyReport));
  assert.ok(dependencyReport.includes('dependency.vr:2:' + (foreign.diagnostic.range.start.character + 1) + '\n' + foreign.diagnostic.message));
  assert.doesNotMatch(dependencyReport, /file:\/\//);
  assert.ok(!dependencyReport.includes(workspace));
  await evaluate("byId('diagnostic-copy-visible').click()");
  await wait('writes.length === 4');
  assert.equal(await evaluate('writes[3]'), dependencyReport);

  // With only foreign findings visible F8 cannot target the dependency's
  // offset in this document, nor switch to another file.
  assert.equal(await next(), missing);
  assert.equal(await evaluate("byId('current-path').textContent"), 'experiment.vr');
  await rpc('Input.insertText', {text:' '}, sessionId);
  await wait("!localRow.isConnected && !foreignRow.isConnected");
  assert.equal(await evaluate('identityButton.isConnected'), false);
  await wait("analyses.at(-1)?.source !== analyses[0].source && findings().length === 1", 60000);
  const second = await evaluate("analyses.at(-1)");
  assert.equal(await evaluate(cards + '.length'), 0);
  await evaluate("identityButton.click()");
  await wait("!byId('notice').hidden && byId('notice-text').textContent.includes('Source changed.')");
  await evaluate("byId('notice-close').click()");
  // The second revision moved the declaration. Its tokens must stay in place
  // when the much later response from the initial source finally arrives.
  const identityMark = "[...editor().querySelectorAll('.cm-sem-function')].find(node => node.textContent === 'identity')";
  await wait(identityMark);
  await evaluate("window.currentIdentity = " + identityMark + "; releaseTokens()");
  await rpc('Runtime.evaluate', {expression:'new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)))', awaitPromise:true}, sessionId);
  assert.equal(await evaluate("currentIdentity.isConnected && currentIdentity.textContent === 'identity'"), true);
  console.log('After edit', second.snapshot.diagnostics.map(describe),
    second.snapshot.dependency_diagnostics.map(item => describe(item.diagnostic)));
  assert.equal(second.path, first.path);
  assert.equal(second.source, source.replace(missing, ' '));
  assert.ok(second.snapshot.project_revision);
  assert.notEqual(second.snapshot.project_revision, first.snapshot.project_revision);
  assert.notEqual(second.snapshot.source_hash, first.snapshot.source_hash);
  assert.ok(!second.snapshot.diagnostics.some(d => d.code === 'E605' && d.message.includes('Missing')));
  assert.ok(second.snapshot.dependency_diagnostics.some(item =>
    item.uri === foreign.uri && item.source_hash === foreign.source_hash && item.diagnostic.code === foreign.diagnostic.code));
  assert.equal(await evaluate("byId('diagnostic-query').value"), 'dependency.vr MissingType');
  assert.equal(await evaluate("findings()[0].querySelector('.diagnostic-message').textContent"), foreign.diagnostic.message);

  // Detached row actions must not copy, navigate or open explanations for a
  // previous revision. A positive control below checks the live code button.
  for (const action of ["localRow.querySelector('.diagnostic-code-button')",
      "foreignRow.querySelector('.diagnostic-code-button')", "localRow.querySelector('[aria-expanded]')",
      "localRow.querySelector('.diagnostic-item')", "foreignRow.querySelector('.diagnostic-item')",
      "copyButton(localRow)", "copyButton(foreignRow)", "actionsButton(localRow)", "oldTooltip"]) {
    await evaluate("byId('notice-close').click()");
    assert.ok(await evaluate("byId('notice').hidden"));
    await evaluate(action + '.click()');
    assert.equal(await evaluate("byId('explain-dialog').open"), false, action);
    assert.equal(await evaluate("byId('notice-text').textContent"), 'Diagnostics changed. Select a current finding.', action);
    assert.equal(await evaluate("byId('notice').hidden"), false, action);
  }
  assert.equal(await evaluate("byId('current-path').textContent"), 'experiment.vr');
  assert.equal(await evaluate("localRow.querySelector('[aria-expanded]').getAttribute('aria-expanded')"), 'false');
  assert.equal(await evaluate("writes.length"), 4);
  assert.equal(await evaluate("editRequests.length"), 0);
  assert.deepEqual(await evaluate('explanations'), []);
  // Identical missing requirements belong to separate declarations. Correct
  // precisely the F8 selection, leaving the other name and dependency intact.
  const unknown = 'UnknownService';
  const ranges = text => text.split('\n').flatMap((line, index) => {
    const character = line.indexOf(unknown);
    if (character < 0) return [];
    return [{start:{line:index, character}, end:{line:index, character:character + unknown.length}}];
  });
  const errors = snapshot => snapshot.diagnostics.filter(d => d.code === 'E605' && d.message.includes(unknown))
    .map(d => d.range).sort((a, b) => a.start.line - b.start.line);
  assert.deepEqual(errors(second.snapshot), ranges(second.source));
  await evaluate("byId('notice-close').click(); filter('E605 UnknownService')");
  assert.equal(await evaluate('findings().length'), 2);
  async function key(code, key, windowsVirtualKeyCode, modifiers = 0) {
    for (const type of ['keyDown','keyUp']) {
      await rpc('Input.dispatchKeyEvent', {type, code, key, windowsVirtualKeyCode, modifiers}, sessionId);
    }
  }
  let current = second;
  for (const remaining of [1, 0]) {
    assert.equal(await next(), unknown);
    if (remaining === 1) {
      // Only the first missing context belongs to this selection.
      await key('Period', '.', 190, await evaluate('/Mac|iPhone|iPad/.test(navigator.platform)') ? 4 : 2);
      await wait("editRequests.length === 1 && byId('dialog').open", 30000);
      const request = await evaluate('editRequests[0]');
      assert.equal(request.method, 'textDocument/codeAction');
      assert.deepEqual(request.range, ranges(second.source)[0]);
      assert.deepEqual(request.diagnostics.map(d => d.range), [request.range]);
      await evaluate("byId('dialog-actions').querySelector('[value=cancel]').click(); editor().focus()");
      await wait("!byId('dialog').open");
      assert.equal(await evaluate('getSelection().toString()'), unknown);
      // Request the second row while the first name is still selected.
      // Opening and cancelling the picker must preserve that selection.
      await evaluate("actionsButton(findings()[1]).click()");
      await wait("editRequests.length === 2 && byId('dialog').open", 30000);
      const finding = await evaluate('editRequests[1]');
      assert.equal(finding.method, 'textDocument/codeAction');
      assert.deepEqual(finding.range, ranges(second.source)[1]);
      assert.deepEqual(finding.diagnostics, second.snapshot.diagnostics.filter(d =>
        d.code === 'E605' && d.range.start.line === finding.range.start.line));
      await evaluate("byId('dialog-actions').querySelector('[value=cancel]').click(); editor().focus()");
      await wait("!byId('dialog').open");
      assert.equal(await evaluate('getSelection().toString()'), unknown);
    } else {
      // Hold a real response until the diagnostic is gone. It cannot open
      // the picker or edit a newer revision even when its offsets still fit.
      await evaluate("window.holdAction = true; actionsButton(findings()[0]).click()");
      await wait("window.releaseAction && editRequests.length === 3", 30000);
      await evaluate("editor().focus()");
    }
    await rpc('Input.insertText', {text:'KnownService'}, sessionId);
    const expected = current.source.replace(unknown, 'KnownService');
    await wait("analyses.at(-1)?.source === " + JSON.stringify(expected) +
      " && findings().length === " + remaining, 60000);
    const updated = await evaluate("analyses.at(-1)");
    assert.notEqual(updated.snapshot.source_hash, current.snapshot.source_hash);
    assert.deepEqual(errors(updated.snapshot), ranges(expected));
    assert.ok(updated.snapshot.dependency_diagnostics.some(item =>
      item.uri === foreign.uri && item.source_hash === foreign.source_hash));
    current = updated;
  }
  assert.ok(!current.snapshot.diagnostics.some(d => d.code === 'E605'));
  await evaluate("releaseAction()");
  await wait("byId('notice-text').textContent.includes('The document changed.') && !byId('notice').hidden");
  assert.equal(await evaluate("byId('dialog').open"), false);
  await evaluate("filter('dependency.vr MissingType')");
  assert.equal(await evaluate('findings().length'), 1);
  console.log('Passed duplicate context, Unicode range and F8 correction checks.');
  await evaluate("byId('notice-close').click(); findings()[0].querySelector('.diagnostic-code-button').click()");
  await wait("byId('explain-dialog').open && explanations.length === 1");
  assert.deepEqual(await evaluate('explanations'), [foreign.diagnostic.code]);
  await evaluate("byId('explain-dialog').close()");
  const renamed = current.source.replace('identity(x: Int) -> Int { x }', 'identity(amount: Int) -> Int { amount }');
  for (const choice of ['cancel', 'apply']) {
    await evaluate([
      "{ editor().focus();",
      "const line = [...editor().querySelectorAll('.cm-line')].at(-1);",
      "const nodes = document.createTreeWalker(line, NodeFilter.SHOW_TEXT);",
      "let offset = line.textContent.indexOf('x: Int');",
      "while (nodes.nextNode()) {",
      "  if (offset < nodes.currentNode.length) { getSelection().collapse(nodes.currentNode, offset); break; }",
      "  offset -= nodes.currentNode.length;",
      "} }",
    ].join('\n'));
    await rpc('Runtime.evaluate', {expression:'new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)))', awaitPromise:true}, sessionId);
    await key('F2', 'F2', 113);
    await wait("byId('dialog').open && byId('dialog-body').querySelector('input')");
    await evaluate("byId('dialog-body').querySelector('input').value = 'amount'; byId('dialog-actions').querySelector('[value=rename]').click()");
    await wait("byId('dialog').open && byId('dialog-body').querySelector('.lint-preview')", 30000);
    const line = current.source.split('\n').at(-1);
    const number = current.source.split('\n').length;
    assert.deepEqual(await evaluate("[...byId('dialog-body').querySelectorAll('.lint-patch code')].map(e => e.textContent)"),
      [line.indexOf('x:'), line.lastIndexOf('x')].map(column => number + ':' + (column + 1)));
    assert.deepEqual(await evaluate("[...byId('dialog-body').querySelectorAll('.lint-remove')].map(e => e.textContent)"), ['x', 'x']);
    assert.deepEqual(await evaluate("[...byId('dialog-body').querySelectorAll('.lint-add')].map(e => e.textContent)"), ['amount', 'amount']);
    assert.equal(await evaluate("editor().querySelector('.cm-line:last-child').textContent"), 'fn identity(x: Int) -> Int { x }');
    await evaluate("byId('dialog-actions').querySelector('[value=" + choice + "]').click()");
    await wait("!byId('dialog').open");
  }
  await wait("analyses.at(-1)?.source === " + JSON.stringify(renamed), 60000);
  assert.equal(await readFile(join(workspace, 'experiment.vr'), 'utf8'), source);
  console.log('Passed code action context, cancel and atomic rename preview checks.');
  // Inspect saved sources through the real host, independently of the editor draft.
  await evaluate([
    "window.choose = (id, value) => { const el = byId(id); el.value = value; el.dispatchEvent(new Event('change')); };",
    "window.lintSearch = text => { const el = byId('lint-filter'); el.value = text; el.dispatchEvent(new Event('input')); };",
    "window.lintRows = () => byId('lint-results').querySelectorAll('.lint-row').length;",
    "filter('dependency.vr MissingType'); level('1'); choose('diagnostics-scope', 'project');",
  ].join('\n'));
  await wait("window.savedLint && !byId('inspect-project').disabled", 60000);
  const files = await evaluate("savedLint.files");
  const failed = files.filter(file => !file.parsed);
  assert.deepEqual(failed.map(file => file.path), ['unparsed.vr']);
  const parseErrors = failed[0].findings.filter(f => f.rule === 'parse-error' && f.severity === 1);
  assert.ok(parseErrors.length > 0);
  const warnings = files.find(file => file.path === 'notes.vr').findings.filter(f =>
    f.rule === 'todo-in-code' && f.severity === 2);
  assert.equal(warnings.length, 61);
  assert.ok(warnings.every(f => f.suggestion === 'TODO(#0000)' && !f.message.includes('#0000')));
  const savedTotal = files.reduce((total, file) => total + file.findings.length, 0);
  assert.equal(await evaluate("byId('diagnostics-count').textContent"), String(savedTotal));
  assert.equal(await evaluate("lintRows()"), 60);
  assert.equal(await evaluate("byId('lint-unparsed').hidden"), false);
  await evaluate("byId('lint-unparsed').querySelector('summary').click()");
  await wait("byId('lint-unparsed').querySelector('button')?.textContent === 'unparsed.vr'");
  await evaluate("lintSearch('NOTES.VR \"code in comment\"'); choose('lint-level', '2')");
  assert.equal(await evaluate('lintRows()'), 0);
  assert.equal(await evaluate("byId('lint-copy-visible').disabled"), true);
  const projectQuery = 'NOTES.VR "comment in code" todo-in-code #0000';
  await evaluate("lintSearch(" + JSON.stringify(projectQuery) + ")");
  const suggestion = await evaluate([
    "{ const entry = byId('lint-results').querySelector('.diagnostic-item');",
    "  const details = byId(entry.getAttribute('aria-describedby'));",
    "  [details.querySelector('dt').textContent, details.querySelector('dd').textContent]; }",
  ].join('\n'));
  assert.deepEqual(suggestion, ['Suggested action', warnings[0].suggestion]);
  assert.equal(await evaluate("byId('diagnostics-count').textContent"), '61/' + savedTotal);
  assert.equal(await evaluate("byId('mobile-result-count').textContent"), '61/' + savedTotal);
  assert.equal(await evaluate("byId('lint-summary').textContent"),
    'Shown 60 · Matches 61 · Total ' + savedTotal + ' · Files parsed ' + (files.length - 1) + '/' + files.length);
  // Compare exact reports with the live workspace.lint reply, including row order
  // and coordinates. Copying must not include the current draft or hidden matches.
  const lintButton = "byId('lint-copy-visible')";
  const beforeLint = await evaluate('writes.length');
  function expectedReports(level, file, rows, suggestion = 'Suggested action') {
    return rows.map(f => {
      const suffix = f.position ? ':' + (f.position.line + 1) + ':' + (f.position.character + 1) : '';
      const advice = f.suggestion?.trim();
      return level + ' ' + f.rule + ' · ' + file + suffix + '\n' + f.message +
        (advice && advice !== f.message.trim() ? '\n\n' + suggestion + '\n• ' + advice : '');
    }).join('\n\n');
  }
  assert.equal(await evaluate("byId('diagnostic-copy-visible').disabled"), true);
  await evaluate("byId('diagnostic-copy-visible').click(); " + lintButton + ".focus()");
  assert.equal(await evaluate('document.activeElement.id'), 'lint-copy-visible');
  await enter();
  await wait("byId('announcer').textContent === 'Diagnostics copied (60)'");
  assert.equal(await evaluate('writes.length'), beforeLint + 1);
  assert.equal(await evaluate('writes.at(-1)'), expectedReports('Warning', 'notes.vr', warnings.slice(0, 60)));
  await evaluate("byId('lint-results').querySelector(':scope > button').click()");
  await wait('lintRows() === 61');
  await evaluate("choose('language', 'ru'); " + lintButton + ".click()");
  await wait("byId('announcer').textContent === 'Скопировано сообщений (61)'");
  assert.equal(await evaluate('writes.at(-1)'), expectedReports('Предупреждение', 'notes.vr', warnings, 'Рекомендация'));
  await evaluate("choose('language', 'en')");
  assert.equal(await evaluate("byId('lint-unparsed').open"), true);
  await evaluate("lintSearch('unparsed.vr parse-error')");
  assert.equal(await evaluate("byId('diagnostics-count').textContent"), '0/' + savedTotal);
  assert.equal(await evaluate("byId('lint-results').textContent"), 'No matching findings');
  assert.equal(await evaluate("byId('lint-unparsed').querySelector('button').textContent"), 'unparsed.vr');
  assert.equal(await evaluate(lintButton + '.disabled'), true);
  await evaluate(lintButton + ".click(); choose('lint-level', '1')");
  assert.equal(await evaluate("lintRows()"), parseErrors.length);
  await evaluate(lintButton + '.click()');
  await wait("writes.length === " + (beforeLint + 3));
  assert.equal(await evaluate('writes.at(-1)'), expectedReports('Error', 'unparsed.vr', parseErrors));
  await evaluate("choose('diagnostics-scope', 'file')");
  assert.equal(await evaluate(lintButton + '.disabled'), true);
  await evaluate(lintButton + ".click()");
  assert.deepEqual(await evaluate("[byId('diagnostic-query').value, byId('diagnostic-level').value]"),
    ['dependency.vr MissingType', '1']);
  await evaluate("choose('diagnostics-scope', 'project')");
  assert.equal(await evaluate("byId('diagnostics-count').textContent"), parseErrors.length + '/' + savedTotal);
  assert.equal(await evaluate(lintButton + '.disabled'), false);
  assert.equal(await evaluate('writes.length'), beforeLint + 3);
  await evaluate("byId('lint-reset').click()");
  assert.equal(await evaluate("lintRows()"), 60);
  assert.equal(await evaluate("byId('diagnostics-count').textContent"), String(savedTotal));
  assert.equal(await readFile(join(workspace, 'experiment.vr'), 'utf8'), source);
  // A pending refresh retires the rendered page immediately, even when the
  // old filter or a queued click fires before the replacement response.
  await evaluate("window.holdLint = true; byId('inspect-project').click()");
  await wait('window.releaseLint && byId("inspect-project").disabled', 60000);
  assert.equal(await evaluate('lintRows()'), 0);
  assert.equal(await evaluate(lintButton + '.disabled'), true);
  await evaluate("lintSearch('unparsed.vr parse-error'); " + lintButton + ".dispatchEvent(new Event('click'))");
  assert.equal(await evaluate('writes.length'), beforeLint + 3);
  await evaluate("byId('notice-close').click(); window.holdLint = false; releaseLint()");
  await wait("!byId('inspect-project').disabled && !" + lintButton + ".disabled");
  await evaluate(lintButton + '.click()');
  await wait("writes.length === " + (beforeLint + 4));
  assert.equal(await evaluate('writes.at(-1)'), expectedReports('Error', 'unparsed.vr', parseErrors));
  await evaluate('window.inspected = savedLint');
  console.log('Passed saved project lint reports, severity, pagination, coverage, refresh and scope checks.');

  // The shorthand names both a field and its value. Only the field should
  // change, even with a non-BMP character before it and the same parameter name.
  const build = 'fn build(cout: Int) -> Row { /* 🧭 */ Row { cout } }';
  const draft = 'type Row is { count: Int };\n' + build;
  const column = build.lastIndexOf('cout');
  const range = {start:{line:1, character:column}, end:{line:1, character:column + 4}};
  const title = 'Use field `count`';
  await evaluate("window.holdAction = false; choose('diagnostics-scope', 'file'); filter('E404 cout'); editor().focus()");
  await key('KeyA', 'a', 65, await evaluate('/Mac|iPhone|iPad/.test(navigator.platform)') ? 4 : 2);
  await rpc('Input.insertText', {text:draft}, sessionId);
  await wait("analyses.at(-1)?.source === " + JSON.stringify(draft) + " && findings().length === 1", 60000);
  const field = await evaluate("analyses.at(-1).snapshot.diagnostics.find(d => d.code === 'E404' && d.message.includes('cout'))");
  assert.deepEqual(field.range, range);
  assert.deepEqual(field.data.verum.suggestedFixes, [{message:title, range, replacement:'count: cout', isMachineApplicable:false}]);
  await evaluate("window.fieldRow = findings()[0]; filter('Use otherfield')");
  assert.equal(await evaluate("findings().length"), 0);
  await evaluate("filter('Use field')");
  assert.ok(await evaluate("findings().length === 1 && findings()[0] === fieldRow"));
  assert.equal(await evaluate("fieldRow.querySelector('.diagnostic-code-button').textContent"), 'E404');
  assert.equal(await evaluate("fieldRow.querySelector('.diagnostic-context').hidden"), true);
  assert.equal(await evaluate("fieldRow.querySelector('.diagnostic-context').childElementCount"), 0);
  assert.equal(await evaluate("fieldRow.querySelector('button[data-tooltip=\"Compiler details\"]').getAttribute('aria-controls') === fieldRow.querySelector('.diagnostic-context').id"), true);
  await evaluate("fieldRow.querySelector('button[data-tooltip=\"Compiler details\"]').click()");
  const review = "fieldRow.querySelector('.diagnostic-context:not([hidden]) button')";
  assert.equal(await evaluate(review + '.textContent'), title);
  for (const choice of ['cancel', 'apply']) {
    const before = await evaluate('editRequests.length');
    await evaluate(review + '.click()');
    await wait("byId('dialog').open && byId('dialog-body').querySelector('.lint-preview')", 30000);
    assert.equal(await evaluate('editRequests.length'), before + 1);
    const request = await evaluate('editRequests.at(-1)');
    assert.equal(request.method, 'textDocument/codeAction');
    assert.equal(request.path, 'experiment.vr');
    assert.equal(request.source, draft);
    assert.deepEqual(request.range, range);
    assert.deepEqual(request.diagnostics, [field]);
    assert.deepEqual(await evaluate("[...byId('dialog-body').querySelectorAll('.lint-patch')].map(p => " +
      "['code', '.lint-remove', '.lint-add'].map(sel => p.querySelector(sel).textContent))"),
      [['2:' + (column + 1), 'cout', 'count: cout']]);
    assert.equal(await evaluate("editor().querySelector('.cm-line:last-child').textContent"), build);
    await evaluate("byId('dialog-actions').querySelector('[value=" + choice + "]').click()");
    await wait("!byId('dialog').open");
  }
  const corrected = draft.replace('Row { cout }', 'Row { count: cout }');
  await wait("analyses.at(-1)?.source === " + JSON.stringify(corrected) + " && !fieldRow.isConnected && !findings().length", 60000);
  const after = await evaluate("analyses.at(-1)");
  assert.equal(after.path, 'experiment.vr');
  assert.deepEqual(after.snapshot.diagnostics.filter(d => d.severity === 1), []);
  assert.equal(await readFile(join(workspace, 'experiment.vr'), 'utf8'), source);
  console.log('Passed E404 field title search, cancel and shorthand value preservation checks.');
  // Studio checks the in-memory document via verum/checkSnapshot and runs
  // stdin with --stdin-filepath. Both must use the canonical source path
  // in stderr, even though the submitted draft differs from the saved file.
  const draftPath = await realpath(join(workspace, 'experiment.vr'));
  const invalid = 'fn main() {\n    let x: Bool = 42; print(x);\n}\n';
  await evaluate("editor().focus(); byId('timeout').value='90'");
  await key('KeyA', 'a', 65, await evaluate('/Mac|iPhone|iPad/.test(navigator.platform)') ? 4 : 2);
  await rpc('Input.insertText', {text:invalid}, sessionId);
  await wait("analyses.at(-1)?.source === " + JSON.stringify(invalid), 60000);
  const position = "document.querySelector('.stderr-location')";
  for (const [index, kind] of ['check', 'run'].entries()) {
    await evaluate("byId('" + kind + "').click()");
    await wait("document.querySelectorAll('.history-row .badge:not(.running)').length >= " + (index + 1), 100000);
    await wait(position, 10000);
    assert.equal(await evaluate(position + ".textContent"), 'experiment.vr:2:19');
    assert.equal(await evaluate("document.querySelector('.stream-codes .diagnostic-code-button').textContent"), 'E400');
    const raw = await evaluate(position + ".closest('.result-stream').querySelector('pre').textContent");
    assert.ok(raw.includes('error<E400>'));
    const rows = raw.split(/\r?\n/);
    const locations = rows.map(row => row.trimStart()).filter(row => row.startsWith('--> '));
    assert.deepEqual(locations, ['--> ' + draftPath + ':2:19'], kind + ' must report the original file and token position');
    const target = rows.indexOf('2 │ ' + invalid.split('\n')[1]);
    assert.ok(target >= 0, kind + ' must print the submitted draft');
    assert.equal(rows[target + 1], '  │ ' + ' '.repeat(18) + '^^');
    await evaluate(position + ".click()");
    await wait("editor().contains(document.activeElement) && getSelection().toString() === '42'");
    assert.equal(await evaluate(position + ".closest('.result-stream').querySelector('pre').textContent"), raw);
    assert.equal(await readFile(join(workspace, 'experiment.vr'), 'utf8'), source);
    await key('End', 'End', 35);
  }
  await rpc('Input.insertText', {text:' '}, sessionId);
  await wait("analyses.at(-1)?.source !== " + JSON.stringify(invalid), 60000);
  await evaluate(position + ".click()");
  await wait("!byId('notice').hidden && byId('notice-text').textContent.includes('does not match this source revision')");
  assert.equal(await readFile(join(workspace, 'experiment.vr'), 'utf8'), source);
  console.log('Passed check and run token selections, code links and stale operation refusal.');

  // Changing the draft left the saved report usable. Saving it must retire
  // both the displayed page and a pending inspection of the old sources.
  await evaluate("byId('diagnostics-tab').click()");
  await wait("!byId('diagnostics-panel').hidden");
  await evaluate("choose('diagnostics-scope', 'project')");
  await wait("!" + lintButton + ".disabled && !byId('inspect-project').disabled", 60000);
  assert.equal(await evaluate('inspected === savedLint'), true);
  await evaluate("window.releaseLint = null; window.holdLint = true; byId('inspect-project').click()");
  await wait("window.releaseLint && byId('inspect-project').disabled", 60000);
  await evaluate("byId('save').click()");
  await wait("byId('dirty-marker').hidden && byId('lint-summary').textContent.includes('Run project lint again.')");
  assert.equal(await evaluate("byId('inspect-project').disabled"), true);
  await evaluate("releaseLint()");
  await wait("!byId('inspect-project').disabled");
  assert.equal(await evaluate('lintRows()'), 0);
  assert.equal(await evaluate(lintButton + '.disabled'), true);
  await evaluate(lintButton + ".dispatchEvent(new Event('click'))");
  assert.equal(await evaluate('writes.length'), beforeLint + 4);
  console.log('Passed project report invalidation after saving a draft.');
  // Jump only within the displayed page. Expanding it changes the last target.
  await evaluate("window.holdLint = false; byId('inspect-project').click()");
  await wait("!byId('inspect-project').disabled && lintRows() > 0", 60000);
  await evaluate("lintSearch(" + JSON.stringify(projectQuery) + "); choose('lint-level', '2'); byId('lint-filter').focus()");
  assert.equal(await evaluate('lintRows()'), 60);
  async function jumpTo(index) {
    await evaluate("byId('lint-filter').focus()");
    assert.equal(await evaluate('document.activeElement.id'), 'lint-filter');
    await key('Enter', 'Enter', 13, index ? 8 : 0);
    const { line, character } = warnings[index].position;
    const cursor = 'Ln ' + (line + 1) + ', Col ' + (character + 1);
    await wait("editor().contains(document.activeElement) && byId('cursor-position').textContent === " +
      JSON.stringify(cursor), 15000);
  }
  await jumpTo(59);
  await evaluate("byId('lint-results').querySelector(':scope > button').click()");
  await wait('lintRows() === 61');
  await jumpTo(60);
  await jumpTo(0);
  assert.equal(await evaluate("byId('lint-filter').value"), projectQuery);
  console.log('Passed search keyboard navigation within displayed module and project results.');


  console.log('Passed Studio diagnostic revision, navigation, copy and stale action checks with ' +
    (mode ? 'local dist assets.' : 'embedded assets.'));
} finally {
  await Promise.all(children.map(async child => {
    if (child.exitCode !== null || child.signalCode !== null || !child.pid) return;
    const exited = once(child, 'exit');
    child.kill(); await exited;
  }));
  await rm(root, {recursive:true, force:true, maxRetries:3});
}
