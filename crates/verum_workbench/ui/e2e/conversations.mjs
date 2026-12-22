// node e2e/conversations.mjs /path/to/verum-studio /path/to/chrome-headless-shell [/path/to/verum]
// VERUM_STUDIO_E2E_STARTUP_MS extends only the packaged server's cold-start budget.
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { mkdtemp, mkdir, writeFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { connectBrowser, studioAddress } from './studio-session.mjs';
import { fileURLToPath } from 'node:url';
import { exerciseHandoffs, inspectRestartedArchive } from './handoffs.mjs';

const [binary, browser, compiler] = process.argv.slice(2);
assert.ok(binary && browser, 'Pass the packaged Studio and Chromium executable paths');
const verum = compiler ? resolve(compiler) : 'verum';
const root = await mkdtemp(join(tmpdir(), 'verum-conversations-'));
const workspace = join(root, 'project');
const children = [];
function launch(executable, args, stdio, env = process.env) {
  const child = spawn(resolve(executable), args, {stdio, env});
  children.push(child);
  return child;
}
try {
  await mkdir(workspace);
  const dataHome = join(root, 'studio-data'); await mkdir(dataHome);
  await writeFile(join(workspace, 'experiment.vr'), 'fn main() -> Int { 42 }');
  const provider = fileURLToPath(new URL('./conversation-provider.mjs', import.meta.url));
  const agy = fileURLToPath(new URL('../../tests/acp/provider.py', import.meta.url));
  async function startStudio() {
    const studio = launch(binary, ['--workspace', workspace, '--codex', provider, '--agy', agy, '--verum', verum], ['ignore','pipe','inherit'],
      {...process.env, VERUM_STUDIO_DATA_HOME:dataHome});
    return studioAddress(studio);
  }
  const {studio, url} = await startStudio();
  const chrome = launch(browser, ['--headless', '--remote-debugging-pipe', '--no-first-run', '--disable-background-networking', '--user-data-dir=' + join(root, 'profile')], ['ignore','ignore','ignore','pipe','pipe']);
  const {rpc, sessionId, evaluate, wait} = await connectBrowser(chrome);
  async function openStudio(address) {
    await rpc('Page.navigate', {url: address.href}, sessionId);
    await wait('document.querySelector("#agent-provider option") && !document.querySelector("#app").inert && document.querySelector(".cm-content")');
    // Each server start has its own origin. A new profile inherits the OS
    // language until the operator chooses one for that origin.
    await evaluate(`window.byId = id => document.getElementById(id);
      window.language = value => { byId('language').value = value; byId('language').dispatchEvent(new Event('change')); };
      language('en');`);
  }
  await openStudio(url);
  await evaluate(`window.choose = n => { byId('agent-conversation').selectedIndex = n; byId('agent-conversation').dispatchEvent(new Event('change')); };
    window.compose = text => { byId('agent-input').value = text; byId('agent-form').requestSubmit(); };
    window.transcript = () => byId('agent-messages').innerText;
    if (byId('agent-body').hidden) byId('agent-restore').click();
    byId('agent-connect').click();`);
  await wait("byId('agent-input').getClientRects().length > 0 && !byId('agent-send').disabled");
  await evaluate("compose('Inspect author source')");
  await wait("transcript().includes('author response')");
  await evaluate("byId('agent-input').value = 'author draft'; byId('new-thread').click()");
  assert.equal(await evaluate("byId('agent-input').value"), '');
  await evaluate("byId('agent-role').value = 'reviewer'; byId('agent-role').dispatchEvent(new Event('change')); compose('Review saved code'); choose(0)");
  await wait("byId('agent-progress').innerText.includes('Other conversations awaiting review')");
  await evaluate("language('ru')");
  assert.equal(await evaluate("byId('agent-progress').innerText"), 'Запросы в других беседах: 1');
  await evaluate("language('en')");
  assert.equal(await evaluate("byId('agent-progress').innerText"), 'Other conversations awaiting review: 1');
  assert.equal(await evaluate("byId('agent-input').value"), 'author draft');
  assert.doesNotMatch(await evaluate('transcript()'), /reviewer response|Review a workspace read/);
  // Even a programmatic activation on the hidden reviewer card must be inert.
  await evaluate("byId('agent-messages').querySelector('.approval .primary').click(); byId('agent-stop').click()");
  await wait("transcript().includes('Turn interrupted')");
  await wait("!byId('agent-next-review').hidden");
  await evaluate("byId('agent-next-review').click()");
  await wait("byId('agent-conversation').selectedIndex === 1 && document.activeElement.matches('.approval')");
  assert.equal(await evaluate("document.activeElement.querySelector('.primary').disabled"), false);
  assert.match(await evaluate('transcript()'), /reviewer response/);
  await wait("byId('agent-sequence').dataset.status === 'incomplete' && byId('agent-sequence').textContent.includes('Awaiting a decision: 1')");
  assert.doesNotMatch(await evaluate('transcript()'), /author response|Turn interrupted/);
  assert.equal(await evaluate("byId('agent-role').value"), 'reviewer');
  await evaluate("byId('agent-messages').querySelector('.approval .primary').click()");
  await wait("transcript().includes('Tool completed') && byId('agent-stop').hidden");
  assert.equal(await evaluate("byId('agent-next-review').hidden"), true);
  await wait("byId('agent-sequence').dataset.status === 'checked' && byId('agent-sequence').textContent.includes('Succeeded: 1 · failed: 0')");
  assert.match(await evaluate("byId('agent-messages').querySelector('.approval details:last-of-type').textContent"), /fn main\(\) -> Int/);
  await evaluate('choose(0)');
  assert.equal(await evaluate("byId('agent-input').value"), 'author draft');

  // Hold selected real HTTP responses to exercise journal recovery and late UI delivery.
  // With a live event stream an idle conversation never needs a follow-up poll.
  // Observe Studio consuming the delayed JSON and let its continuations finish
  // before checking that a stale reply did not reactivate the card.
  await evaluate(`window.card = i => document.querySelectorAll('#agent-messages > div:not([hidden]) > .approval')[i];
    window.holdReply = async (response, key) => {
      await new Promise(resolve => { window['release' + key] = resolve; });
      const read = response.json.bind(response);
      response.json = async () => {
        const body = await read();
        requestAnimationFrame(() => { window['consumed' + key] = true; });
        return body;
      };
    };
    window.fields = el => Object.fromEntries([...el.querySelectorAll('dt')].map(dt => [dt.textContent, dt.nextElementSibling.textContent]));
    window.previews = []; window.receiptReads = []; window.checkReviews = [];
    const send = window.fetch.bind(window);
    let journalReady;
    const recovery = new Promise(resolve => { journalReady = resolve; });
    window.fetch = async (url, options) => {
      if (url !== '/api') return send(url, options);
      const {method, params} = JSON.parse(options.body);
      if (method === 'operation.read') receiptReads.push(params.id);
      if (method === 'agent.respond' && params.threadId === '4') checkReviews.push(params.reviewId);
      const scopedPoll = method === 'agent.events' && params.threadId === '3';
      if (scopedPoll) await recovery;
      const response = await send(url, options);
      if (method === 'agent.request' && params.method === 'turn/start' && params.params.threadId === '3') journalReady();
      if (scopedPoll) {
        const {result} = await response.clone().json();
        if (result.recoveredReviews.length) { window.recoveredId = result.recoveredReviews[0].reviewId; window.recoveredConnection = result.connectionId; }
      }
      if (method === 'agent.preview') {
        previews.push(params);
        if (window.holdPreview) await holdReply(response, 'Preview');
      }
      return response;
    };
    byId('new-thread').click();`);
  await wait("byId('agent-conversation').selectedIndex === 2");
  await evaluate("compose('Review execution')");
  await wait("window.recoveredId && card(0)?.querySelector('.primary')");
  const source = 'print("<b>λ</b>");\r\n';
  assert.deepEqual(await evaluate('fields(card(0))'), {
    Operation: 'Execution', 'File path': 'experiment.vr', 'Source mode': 'Script entry', 'Time limit': '60,000 ms',
    'Script permissions': 'Source / CLI defaults', 'Runtime diagnostics': 'Off',
    Executable: verum, 'Source SHA-256': createHash('sha256').update(source).digest('hex'),
  });
  assert.deepEqual(await evaluate('previews[0]'), { connectionId:await evaluate('recoveredConnection'), reviewId: await evaluate('recoveredId'), threadId: '3' });
  assert.equal(await evaluate("card(0).querySelector('details').open"), false);
  await evaluate("card(0).querySelector('summary').click(); language('ru')");
  assert.equal(await evaluate("card(0).querySelector('details pre').textContent"), source);
  assert.equal(await evaluate("fields(card(0))['Разрешения скрипта']"), 'Из исходника / настройки CLI');
  await evaluate("language('en'); card(0).querySelector('.approval-actions button').click()");
  await wait("card(1)?.querySelector('.preview-error')");
  assert.match(await evaluate('card(1).textContent'), /Execution plan unavailable.*Timeout/s);
  assert.equal(await evaluate("card(1).querySelector('.primary')"), null);
  await evaluate("window.holdPreview = true; card(1).querySelector('.approval-actions button').click()");
  await wait("window.releasePreview && card(1).textContent.includes('Request declined.') && card(2)");
  assert.equal(await evaluate("card(2).querySelector('.primary')"), null);
  await evaluate("byId('agent-stop').click()");
  await wait("card(2).textContent.includes('This review is no longer pending.')");
  await evaluate('releasePreview()');
  await wait('window.consumedPreview');
  await wait("byId('agent-sequence').dataset.status === 'checked' && byId('agent-sequence').textContent.includes('declined: 2')");
  assert.equal(await evaluate("card(2).querySelector('.primary, .approval-plan')"), null);
  assert.equal(await evaluate("card(2).querySelector('button').disabled"), true);
  assert.equal(await evaluate('new Set(previews.map(p => p.reviewId)).size'), 3);
  await evaluate("window.holdPreview = false; byId('new-thread').click()");
  await wait("byId('agent-conversation').selectedIndex === 3");
  await evaluate("compose('Check both source revisions')");
  for (const index of [0, 1]) {
    await wait(`card(${index})?.querySelector('.primary')`);
    await evaluate(`card(${index}).querySelector('.primary').click()`);
    await wait(`card(${index})?.querySelector('[data-key="response"] pre')`, 75000);
    const result = await evaluate(`JSON.parse(card(${index}).querySelector('[data-key="response"] pre').textContent).tool_result`);
    assert.equal(result.status, index ? 'failed' : 'succeeded', result.error || result.stderr);
    assert.equal(await evaluate(`card(${index}).querySelector('.approval-actions button').textContent`), 'Open operation receipt');
  }
  await wait("card(2)?.querySelector('.primary') && byId('agent-sequence').dataset.status === 'incomplete'");
  assert.equal(await evaluate("card(2).querySelector('.primary').textContent"), 'Allow inspection');
  await evaluate("card(2).querySelector('.primary').click()");
  await wait("card(2)?.querySelector('[data-key=\"response\"] pre')");
  const inspection = await evaluate("JSON.parse(card(2).querySelector('[data-key=\"response\"] pre').textContent)");
  assert.equal(inspection.success, true);
  assert.equal(inspection.tool_result.threadId, '4');
  assert.equal(inspection.tool_result.actionSequence.status, 'checked');
  assert.deepEqual([inspection.tool_result.actionSequence.succeeded, inspection.tool_result.actionSequence.failed,
    inspection.tool_result.actionSequence.retained], [1, 1, 6]);
  const answered = await evaluate('checkReviews');
  assert.equal(new Set(answered).size, 3);
  assert.equal(inspection.tool_result.actionSequence.inspecting_review, answered[2]);
  // The browser's next observation includes the completed inspection itself.
  await wait("byId('agent-sequence').dataset.status === 'checked' && byId('agent-sequence').textContent.includes('Succeeded: 2 · failed: 1')");
  await evaluate(`window.receipt = () => JSON.parse(byId('result-detail').querySelector('[data-key="receipt"] pre')?.textContent || 'null');
    window.fromCard = i => JSON.parse(card(i).querySelector('[data-key="response"] pre').textContent).tool_result;
    language('ru');`);
  assert.equal(await evaluate("byId('sequence-status').textContent"), 'Порядок действий · проверено');
  for (const index of [1, 0]) {
    assert.equal(await evaluate(`card(${index}).querySelector('.approval-actions button').textContent`), 'Открыть отчёт об операции');
    await evaluate(`card(${index}).querySelector('.approval-actions button').click()`);
    await wait(`byId('operations-tab').getAttribute('aria-selected') === 'true' && receipt()?.id === fromCard(${index}).id && document.activeElement?.dataset.focusKey === receipt().id`);
    assert.equal(await evaluate('receiptReads.at(-1)'), await evaluate('receipt().id'));
    assert.equal(await evaluate('receipt().status'), index ? 'failed' : 'succeeded');
    assert.equal(await evaluate('receipt().agent.review_id'), await evaluate(`previews[${index + 3}].reviewId`));
  }
  await exerciseHandoffs(evaluate, wait);
  // Hold a real verification response, not the review journal. An independent
  // thread must still receive and finish its own request while this is pending.
  await evaluate(`window.holdSource = true;
    const sourceTransport = window.fetch.bind(window);
    window.fetch = async (url, options) => {
      if (url !== '/api') return sourceTransport(url, options);
      const call = JSON.parse(options.body);
      const response = await sourceTransport(url, options);
      if (call.method === 'proposal.verify' && window.holdSource) await holdReply(response, 'Source');
      return response;
    };
    choose(0); compose('Review fixture source');`);
  await wait("window.releaseSource && lastCard()?.textContent.includes('Checking the proposed edit')", 75000);
  assert.equal(await evaluate("lastCard().querySelector('.primary')"), null);
  await evaluate("window.pendingSource = lastCard(); choose(3); compose('Read inbox evidence')");
  await wait("lastCard()?.textContent.includes('Review inbox access') && lastCard().querySelector('.primary')");
  await evaluate("lastCard().querySelector('.approval-actions button').click()");
  await wait("lastCard().textContent.includes('Request declined.') && byId('agent-stop').hidden");
  await evaluate("byId('agent-next-review').click()");
  await wait("document.activeElement === pendingSource");
  await evaluate("pendingSource.querySelector('.approval-actions button').click()");
  await wait("pendingSource.textContent.includes('Request declined.') && byId('agent-stop').hidden");
  await evaluate("window.holdSource = false; releaseSource()");
  await wait("window.consumedSource");
  assert.equal(await evaluate("pendingSource.querySelector('.primary, .verify-gate')"), null);
  await evaluate("compose('Review fixture source')");
  await wait("lastCard() !== pendingSource && lastCard()?.querySelector('.verify-gate') && lastCard().querySelector('.primary')", 75000);
  await evaluate("lastCard().querySelector('.approval-actions button').click()");
  await wait("lastCard().textContent.includes('Request declined.') && byId('agent-stop').hidden");
  const stopped = once(studio, 'exit'); studio.kill(); await stopped;
  const replacement = await startStudio();
  await openStudio(replacement.url);
  await inspectRestartedArchive(evaluate, wait);
  console.log('Passed concurrent conversations, exact execution evidence, action-order inspection, reviewed Codex/Antigravity transfers, and project history across server restart.');
} finally {
  await Promise.all(children.map(async child => {
    if (child.exitCode !== null || child.signalCode !== null) return;
    const exited = once(child, 'exit');
    child.kill(); await exited;
  }));
  await rm(root, {recursive: true, force: true, maxRetries: 3});
}
