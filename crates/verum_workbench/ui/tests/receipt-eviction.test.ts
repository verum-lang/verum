import test from 'node:test';
import assert from 'node:assert/strict';
import { knownReceiptVersions, mergeReceipts, type Receipt } from '../src/model.ts';
import { visibleReceipts } from '../src/receipt-history.ts';

function operation(index: number, status: Receipt['status'] = 'succeeded'): Receipt {
  return {
    id: String(index), kind: 'run', path: 'main.vr', source_hash: 'abcd', status,
    stdout: '', stderr: '', exit_code: status === 'running' ? null : 0, elapsed_ms: 0,
    version: status === 'running' ? 0 : 1, started_unix_ms: index,
  };
}

test('the oldest running operation remains cancellable as the history rolls over', () => {
  const running = operation(0, 'running');
  let local = [running, ...Array.from({ length: 127 }, (_, i) => operation(i + 1))];
  for (let index = 128; index < 384; index++) {
    local = mergeReceipts(local, [operation(index)]);
    assert.equal(local.length, 128);
    assert.deepEqual(visibleReceipts(local, running.path, 'running', ''), [running]);
    assert.equal(local[1].id, String(index - 126));
    assert.equal(knownReceiptVersions(local)?.[running.id], 0);
  }
  const withCompletion = mergeReceipts(local, [operation(384), operation(0, 'cancelled')]);
  assert.deepEqual(withCompletion, [...local.slice(1), operation(384)]);
});

test('a delta evicts exactly the host IDs even when a terminal record was locked', () => {
  const running = operation(0, 'running');
  const history = [running, ...Array.from({ length: 127 }, (_, i) => operation(i + 1))];
  const started = operation(128, 'running');
  const next = mergeReceipts(history, [started], ['2']);
  assert.deepEqual(next, [running, history[1], ...history.slice(3), started]);
  assert.equal(next[1], history[1]);
  assert.equal(knownReceiptVersions(next)?.['2'], undefined);
  assert.deepEqual(mergeReceipts(next, [], []), next);
  assert.equal(history.length, 128);
  assert.equal(history[2].id, '2');
});

test('completion followed by eviction between polls leaves no phantom running job', () => {
  const history = Array.from({ length: 128 }, (_, i) => operation(i, 'running'));
  const fresh = operation(128, 'running');
  const next = mergeReceipts(history, [fresh], ['41']);
  assert.equal(next.length, 128);
  assert.equal(next[0], history[0]);
  assert.deepEqual(visibleReceipts(next, 'main.vr', 'running', '41'), []);
  assert.deepEqual(next, [...history.slice(0, 41), ...history.slice(42), fresh]);
});

test('a removal without a replacement prunes only the identified receipts', () => {
  const history = [operation(4), operation(5), operation(6)];
  const removed = ['4', '6'];
  const next = mergeReceipts(history, [], removed);
  assert.deepEqual(knownReceiptVersions(next), { '5': 1 });
  assert.deepEqual(mergeReceipts(next, [], removed), next);
});

test('an earlier list response keeps a newer operation.read revision and unknown IDs', () => {
  const current = operation(1, 'cancelled');
  const newer = operation(2, 'running');
  const next = mergeReceipts([operation(0), current, newer], [operation(1, 'running')], ['0']);
  assert.deepEqual(next, [current, newer]);
});
