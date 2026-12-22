import test from 'node:test';
import assert from 'node:assert/strict';
import { parseHTML } from 'linkedom';
import type { Receipt } from '../src/model.ts';
import { historyRefresh, historyRows, visibleReceipts } from '../src/receipt-history.ts';

const { document, Node, HTMLButtonElement } = parseHTML('<html><body></body></html>');
Object.assign(globalThis, {document, Node, HTMLButtonElement});
const proof: Receipt = {
  path: 'math/Основы.vr', declaration: 'identity', kind: 'proof', source_hash: 'f03cd2e3',
  id: 'A', status: 'succeeded', stdout: 'console-only', stderr: '', elapsed_ms: 1, exit_code: 0,
};
const script: Receipt = { ...proof, id:'B', path:'lab/run.vr', declaration: null, kind:'run', status:'running',
  agent:{ conversation:'Plan-35', connection:'local', turn:'turn-2', review_id:'review-991' }};
const suite: Receipt = { ...proof, id:'C', kind:'test', test_filter:'angles', declaration:null, status:'inconclusive' };
const values = [proof, script, suite];

test('a burst during a history read gets one trailing snapshot, even after a failure', async () => {
  for (const failed of [false, true]) {
    let release!: () => void;
    const wait = new Promise<void>(resolve => { release = resolve; });
    const seen: string[] = [];
    let status = 'running';
    const refresh = historyRefresh(async () => {
      seen.push(status);
      if (seen.length === 1) {
        await wait;
        if (failed) throw new Error('read failed');
      }
    });
    const initial = refresh();
    assert.equal(refresh(), initial);
    await Promise.resolve();
    status = 'succeeded';
    const completion = refresh();
    for (let i = 0; i < 500; i++) assert.equal(refresh(), completion);
    assert.deepEqual(seen, ['running']);
    release();
    if (failed) await assert.rejects(initial, /read failed/);
    else await initial;
    await completion;
    assert.deepEqual(seen, ['running', 'succeeded']);
  }
});
test('receipt filters use operation metadata, never project-wide success as file evidence', () => {
  const ids = (scope: string, query = '') => visibleReceipts(values, proof.path, scope, query).map(r => r.id);
  assert.deepEqual(ids('all'), ['C','B','A']);
  assert.deepEqual(ids('all','основы IDEntity f03'), ['A']);
  assert.deepEqual(ids('file'), ['A']);
  assert.deepEqual(ids('attention','angLes'), ['C']);
  assert.deepEqual(ids('agent','plan-35 991'), ['B']);
  assert.deepEqual(ids('proof'), ['A']);
  assert.deepEqual(ids('running'), ['B']);
  assert.deepEqual(ids('all','console-only'), []);
  assert.deepEqual(values.map(r => r.id), ['A','B','C']);
  for (const status of ['failed','exhausted','unsupported','inconclusive'] as const) {
    assert.equal(visibleReceipts([{...proof,status}], '', 'attention','').length, 1);
  }
});
test('polls keep row identity, selected operation and evidence target as filtered results change', () => {
  const host = document.createElement('div');
  let opened = '';
  const render = historyRows(host, id => { opened = id; });
  render([script, proof], 'A', () => 0);
  const first = host.firstElementChild!, last = host.lastElementChild!;
  const time = last.querySelector('.history-time')!.firstChild;
  render([suite, script, proof], 'B', r => r === script ? 2000 : 1);
  assert.equal(host.children[1], first);
  assert.equal(host.lastElementChild, last);
  assert.equal(last.querySelector('.history-time')!.firstChild, time);
  assert.equal(first.getAttribute('aria-current'), 'true');
  assert.match(first.textContent!, /2s/);
  (first as HTMLButtonElement).click();
  assert.equal(opened, 'B');
  render([{...script,status:'failed', version:4}], 'B', () => 2560);
  assert.equal(host.firstElementChild, first);
  assert.equal(host.childElementCount, 1);
  assert.match(first.textContent!, /failed/);
  render([], null, () => 0);
  assert.equal(host.childElementCount, 0);
});
