// Test the actual embedded bundle against a local Studio and a real module check.
// node e2e/operation-history.mjs /path/to/verum /path/to/chrome-headless-shell [/path/to/verum-source-replay [/path/to/verum-studio]]
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { join, resolve } from 'node:path';
import { tmpdir } from 'node:os';
import { connectBrowser, studioAddress } from './studio-session.mjs';

const [binary, browser, worker, standalone] = process.argv.slice(2);
assert.ok(binary && browser, 'Pass Verum CLI and Chromium executable paths');
const root = await mkdtemp(join(tmpdir(), 'verum-history-'));
const children = [];
try {
  const workspace = join(root, 'workspace');
  await mkdir(workspace);
  const original = 'fn main() -> Int { 42 }\n';
  const identity = 'theorem identity(A: Type, x: A): A proof = x;';
  await writeFile(join(workspace, 'experiment.vr'), original);
  if (worker) await writeFile(join(workspace, 'sibling.vr'), identity);
  const args = standalone ? ['--workspace', workspace, '--verum', resolve(binary)] : ['studio', workspace];
  if (worker) args.push('--proof', resolve(worker));
  const studio = spawn(resolve(standalone ?? binary), args, {
    stdio: ['ignore','pipe','inherit'], env: {...process.env, VERUM_STUDIO_DATA_HOME: join(root, 'data')},
  });
  children.push(studio);
  const {url} = await studioAddress(studio);
  const chrome = spawn(resolve(browser), ['--headless', '--remote-debugging-pipe', '--no-first-run',
    '--disable-background-networking', '--user-data-dir=' + join(root, 'profile')],
    {stdio:['ignore','ignore','ignore','pipe','pipe']});
  children.push(chrome);
  const {rpc, sessionId, evaluate, wait, events} = await connectBrowser(chrome);
  const errors = [];
  events.set('Runtime.exceptionThrown', event => errors.push(event.exceptionDetails.text));
  await rpc('Page.enable', {}, sessionId);
  await rpc('Runtime.enable', {}, sessionId);
  // Hold a real analysis response, never substitute declarations or judgments.
  await rpc('Page.addScriptToEvaluateOnNewDocument', {source: `
    localStorage.setItem('verum.studio.language', 'en');
    window.tacticCalls = 0;
    const send = window.fetch.bind(window);
    window.fetch = async (url, options) => {
      const request = options?.body && new URL(url, location.href).pathname === '/api'
        ? JSON.parse(options.body) : null;
      if (request?.method === 'proof.tactic_try') ++window.tacticCalls;
      const response = await send(url, options);
      if (window.holdAnalysis && request?.method === 'language.request'
        && request.params?.method === 'analyze' && request.params.source.includes('theorem identity')) {
        await new Promise(resolve => { window.releaseAnalysis = resolve; });
      }
      return response;
    };
  `}, sessionId);
  await rpc('Page.navigate', {url: url.href}, sessionId);
  await wait("document.querySelector('.cm-content') && !document.getElementById('app').inert");
  await evaluate(`window.byId = id => document.getElementById(id);
    window.select = (id, value, type='change') => { const el = byId(id); el.value = value; el.dispatchEvent(new Event(type)); };
    window.rows = () => Array.from(document.querySelectorAll('#operation-rows button'));
    window.details = () => byId('result-detail').dataset.receipt;
    select('language','en');`);
  await wait("!byId('check').disabled && document.querySelector('.cm-content').innerText.includes('42')");
  await evaluate("byId('check').click()");
  await wait("rows().length === 1 && rows()[0].querySelector('.succeeded') && details() && byId('operation-query').getClientRects().length", 90000);
  const id = await evaluate("details()");
  assert.equal(await evaluate('rows()[0].dataset.focusKey'), id);
  await evaluate("window.firstRow = rows()[0]; select('operation-query', 'EXPERIMENT.VR', 'input')");
  assert.equal(await evaluate('firstRow === rows()[0]'), true);
  await evaluate("select('operation-scope', 'attention')");
  assert.equal(await evaluate('rows().length'), 0);
  assert.equal(await evaluate("byId('result-detail').hasAttribute('data-receipt')"), false);
  assert.equal(await evaluate("byId('result-detail').querySelector('pre') === null"), true);
  await evaluate("select('language','ru')");
  assert.match(await evaluate("byId('result-detail').innerText"), /Сбросить фильтры/);
  await evaluate("byId('result-detail').querySelector('button').click()");
  assert.equal(await evaluate("document.activeElement.id"), 'operation-query');
  assert.equal(await evaluate('details()'), id);
  for (const type of ['keyDown','keyUp']) await rpc('Input.dispatchKeyEvent', {type, key:'ArrowDown', code:'ArrowDown'}, sessionId);
  assert.equal(await evaluate('document.activeElement.dataset.focusKey'), id);
  await evaluate("document.querySelector('.cm-content').focus()");
  await rpc('Input.insertText', {text:'// changed\n'}, sessionId);
  await wait("byId('result-detail').querySelector('.badge.stale')?.textContent === 'Другая версия'");
  await evaluate("select('language','en')");
  assert.match(await evaluate("byId('result-summary').textContent"), /Different revision/);
  if (worker) {
    const replace = async text => {
      await evaluate("document.querySelector('.cm-content').focus()");
      const modifiers = await evaluate('/Mac|iPhone|iPad/.test(navigator.platform)') ? 4 : 2;
      for (const type of ['keyDown','keyUp']) {
        await rpc('Input.dispatchKeyEvent', {type, key:'a', code:'KeyA', windowsVirtualKeyCode:65, modifiers}, sessionId);
      }
      await rpc('Input.insertText', {text}, sessionId);
      await wait("document.querySelector('.cm-content').innerText.trim() === " + JSON.stringify(text));
    };
    await evaluate(`window.inspector = () => byId('proof-infoview-body');
      window.prove = () => Array.from(inspector().querySelectorAll('button')).find(b => b.textContent === 'Check declaration');
      window.holdAnalysis = true;
      byId('inspect-tab').click();`);
    await replace(identity);
    await wait("prove() && inspector().innerText.includes('Unchecked')", 45000);
    await wait("window.releaseAnalysis", 45000);
    assert.equal(await evaluate("prove().disabled"), true);
    await evaluate("window.holdAnalysis = false; window.releaseAnalysis()");
    await wait("prove() && !prove().disabled", 45000);
    assert.equal(await evaluate("!!inspector().querySelector('.succeeded')"), false);
    await evaluate(`window.draft = inspector().querySelector('.tactic-repl-input');
      draft.focus(); draft.value = 'exact x'; draft.dispatchEvent(new Event('input'));
      draft.setSelectionRange(1, 5, 'backward');
      window.refreshed = false;
      const observer = new MutationObserver(() => { window.refreshed = true; observer.disconnect(); });
      observer.observe(byId('cbgr-heatmap-body'), {childList: true});
      byId('inspect-refresh').click();`);
    await wait('window.refreshed');
    assert.deepEqual(await evaluate("[draft === document.activeElement, draft.value, draft.selectionStart, draft.selectionEnd, draft.selectionDirection]"),
      [true, 'exact x', 1, 5, 'backward']);
    assert.equal(await evaluate('prove().disabled'), false, 'Inspector refresh disabled the current theorem');
    await evaluate('prove().click()');
    await wait("rows().length === 2 && !rows()[0].querySelector('.running') && details() === rows()[0].dataset.focusKey", 90000);
    assert.equal(await evaluate("!!rows()[0].querySelector('.succeeded')"), true,
      await evaluate("byId('result-detail').querySelector('.result-heading').innerText + ' ' + byId('result-detail').querySelector('.result-meta').innerText"));
    const verified = await evaluate("details()");
    await evaluate("byId('inspect-tab').click()");
    await wait("inspector().querySelector('button.succeeded')?.textContent === 'Verified'", 45000);
    assert.equal(await evaluate("draft === inspector().querySelector('.tactic-repl-input') && draft.value === 'exact x'"), true);
    await evaluate("inspector().querySelector('button.succeeded').click()");
    assert.equal(await evaluate("details()"), verified);
    assert.equal(await evaluate("document.activeElement.dataset.focusKey"), verified);
    await evaluate("byId('inspect-tab').click()");
    // Same theorem, same text and line, different open document. The first
    // tab is unsaved. Neither its proof judgment nor its draft may migrate.
    await evaluate(`window.field = () => inspector().querySelector('.tactic-repl-input');
      window.tab = path => [...document.querySelectorAll('.editor-tab')].find(tab => tab.title === path);
      document.querySelector('.tree-entry[data-path="sibling.vr"]').click();`);
    await wait("byId('current-path').textContent === 'sibling.vr' && field() && inspector().innerText.includes('Unchecked')", 45000);
    assert.equal(await evaluate("field().value"), '');
    assert.equal(await evaluate("!!inspector().querySelector('.succeeded')"), false);
    await evaluate("field().value = 'intro'; field().dispatchEvent(new Event('input')); tab('experiment.vr').click()");
    await wait("byId('current-path').textContent === 'experiment.vr' && field() && inspector().querySelector('button.succeeded')", 45000);
    assert.deepEqual(await evaluate("[field().value, field().selectionStart, field().selectionEnd, field().selectionDirection]"),
      ['exact x', 1, 5, 'backward']);
    assert.equal(await evaluate("window.tacticCalls"), 0);
    assert.equal(await evaluate("rows().length"), 2);
    assert.equal(await readFile(join(workspace, 'sibling.vr'), 'utf8'), identity);
    await evaluate("window.draft = field()");
    await replace('theorem identity(A: Type, x: A): A proof = A;');
    await wait("prove() && !prove().disabled && inspector().innerText.includes('Unchecked')", 45000);
    assert.equal(await evaluate("!draft.isConnected && inspector().querySelector('.tactic-repl-input').value === ''"), true);
    assert.equal(await evaluate("!!inspector().querySelector('.succeeded')"), false);
    await evaluate("prove().click()");
    await wait("rows()[0].querySelector('.failed')", 90000);
    await evaluate("byId('inspect-tab').click()");
    await wait("inspector().querySelector('button.failed')?.textContent === 'Rejected'", 45000);
    await evaluate("inspector().querySelector('button.failed').click()");
    assert.notEqual(await evaluate("details()"), verified);
    console.log('Passed unchecked, verified, changed and rejected theorem, including both receipt links.');
    await evaluate("select('source-mode', 'script')");
    await replace('let answer = 6 * 7; print(answer);');
    await wait("!byId('run').disabled && byId('source-mode').value === 'script'");
    await evaluate("byId('run').click()");
    await wait("rows().length === 4 && !rows()[0].querySelector('.running') && details() === rows()[0].dataset.focusKey", 90000);
    assert.equal(await evaluate("!!rows()[0].querySelector('.succeeded')"), true);
    assert.equal(await evaluate("byId('result-detail').querySelector('.stdout pre')?.textContent.trim()"), '42');
    assert.equal(await readFile(join(workspace, 'experiment.vr'), 'utf8'), original);
    await evaluate("select('source-mode', 'source')");
    await wait("byId('result-detail').querySelector('.badge.stale')");
    console.log('Passed script execution, retained source, and mode-specific result invalidation.');
  }
  for (const width of [1440, 768, 390]) {
    await rpc('Emulation.setDeviceMetricsOverride', {width, height:840, deviceScaleFactor:1, mobile:false}, sessionId);
    await evaluate("document.querySelector('button[data-pane=results]')?.click()");
    await wait("byId('operation-query').getClientRects().length");
    assert.equal(await evaluate("byId('history').scrollWidth <= byId('history').clientWidth + 1"), true);
    assert.equal(await evaluate("document.documentElement.scrollWidth <= innerWidth + 1"), true);
  }
  assert.deepEqual(errors, []);
  console.log('Passed stored operation identity, filtering, reset, keyboard, stale summary, English and Russian, and three viewport widths.');
} finally {
  await Promise.all(children.map(async child => {
    if (child.exitCode !== null || child.signalCode !== null || !child.pid) return;
    const exited = once(child, 'exit');
    child.kill(); await exited;
  }));
  await rm(root, {recursive:true, force:true, maxRetries:3});
}
