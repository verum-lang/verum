// Independent journal approvals over the existing serial fixture. No GST
// checkout, build, network access or modifications to the fixture are needed.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [attempts, exposure, vectors, lib] = process.argv.slice(2);
const detailed = process.argv[6] === '--details';
assert.equal(process.argv.length, detailed ? 7 : 6,
             'node controls.mjs ATTEMPTS EXPOSURE VECTORS BLAKE3_JS [--details]');
const adapter = fileURLToPath(new URL('./compose.py', import.meta.url));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
assert.equal(sha(readFileSync(lib)), 'bc25a8f6c50acabf3781c44ec55cb364b00f6f3f4349d841813a1057a8af2f20');
const {blake3} = await import(pathToFileURL(resolve(lib)).href);
const encode = data => Buffer.from(JSON.stringify(data));
const approve = bytes => ({sha256: sha(bytes), blake3: Buffer.from(blake3(bytes)).toString('hex')});
const read = name => readFileSync(join(vectors, 'identical-replies', name + '.json'));
const register = sha(read('REGISTER'));
assert.equal(register, 'fa532de619b7f51d0766249f93d4171843e3d296dc79d0493f328fdcd35bce5a');
assert.equal(sha(read('APPROVAL')), '58ac4d5099617f9be26529b7831928d3dda0f36eb227829e54c4ffb85cad8023');
const fixed = JSON.parse(read('APPROVAL'));
const evidence = read('E');
assert.deepEqual(approve(evidence), fixed.receiver);
assert.deepEqual(approve(read('JA')), fixed.attempts);
assert.deepEqual(approve(read('JX')), fixed.redelivery);
const folder = mkdtempSync(join(tmpdir(), 'paid-serial-'));
const save = (name, bytes) => writeFileSync(join(folder, name + '.json'), bytes);
const calls = [];
const replays = detailed ? [] : undefined;

// Keep the original call ledger intact. Only project observed worker fields.
function detail(name, result) {
  const {approval_sha256: approval, stage, outcome, reason, attempts: a, redelivery: x} = result;
  const summary = part => part == null ? null : {
    outcome: part.outcome, reason: part.reason ?? null,
  };
  return {
    name, approval, stage, outcome, reason: reason ?? null,
    attempts: summary(a),
    redelivery: x == null ? null : {...summary(x), event: x.event ?? null},
  };
}

function run(name, mode, approval, reason, source = 'matched', attempt = 'matched') {
  const early = reason && !['component_unknown', 'source_order'].includes(reason);
  const proc = spawnSync('python3', ['-IB', adapter, mode, attempts, exposure, folder, register, approval],
      {input: early ? Buffer.from('invalid receiver') : evidence, timeout: 30000});
  if (proc.error) throw proc.error;
  assert.equal(proc.stderr.length, 0, name);
  const result = JSON.parse(proc.stdout);
  assert.equal(proc.status, reason ? 1 : 0, name);
  assert.equal(result.outcome, reason ? 'unknown' : mode === 'approve' ? 'approved' : 'matched', name);
  assert.equal(result.reason, reason, name);
  assert.equal(result.approval_sha256, approval, name);
  assert.equal(result.registration_sha256, register, name);
  assert.equal(result.execution, 'not_checked');
  assert.equal(result.payment, 'not_checked');
  assert.equal(result.decision, null);
  assert.equal(result.transfer, null);
  if (early || mode === 'approve') {
    assert.equal(result.stage, 'approval', name);
    for (const field of ['receiver_sha256', 'attempts', 'redelivery']) assert.ok(!(field in result), name);
  } else {
    assert.equal(result.receiver_sha256, fixed.receiver.sha256, name);
    assert.equal(result.attempts.outcome, attempt === 'matched' ? 'matched' : 'unknown', name);
    assert.equal(result.attempts.reason ?? result.attempts.outcome, attempt, name);
    assert.equal(result.redelivery.reason ?? result.redelivery.outcome, source, name);
    if (source === 'matched') {
      assert.equal(result.redelivery.executions, 2, name);
      assert.equal(result.redelivery.deliveries, name === 'late-retry' ? 3 : 2, name);
    }
  }
  if (reason) assert.ok(!('projected' in result), name);
  else if (mode === 'replay') assert.equal(result.projected, 2, name);
  calls.push({name, mode, approval, result: reason ?? result.outcome});
  if (detailed && mode === 'replay') replays.push(detail(name, result));
  return result;
}

function control(name, edit, {before, after, source, attempt, reclose = false} = {}) {
  const a = JSON.parse(read('JA')), x = JSON.parse(read('JX'));
  edit(a, x);
  if (reclose) {
    x.events.forEach((event, i) => { event.sequence = i; });
    x.closed_pin = sha(encode([x.root, 'closed', x.events]));
  }
  const ja = encode(a), jx = encode(x);
  const post = encode({...fixed, attempts: approve(ja), redelivery: approve(jx)});
  save('JA', ja);
  save('JX', jx);
  save('APPROVAL', post);
  run(name, 'approve', sha(post), before);
  return run(name, 'replay', sha(post), before ?? after, source, attempt);
}

try {
  for (const name of ['REGISTER', 'PLAN', 'P']) save(name, read(name));
  const original = control('original', () => {});
  // JX transport may reorder members. The independently closed source log
  // retains the profile's canonical event order.
  control('reordered-members', (_, x) => {
    x.events[0] = Object.fromEntries(Object.entries(x.events[0]).reverse());
  });
  control('other-instance', a => { a.run.instance = 'evening'; }, {before: 'run_mismatch'});
  control('other-context', a => { a.rows[1].suffix.context.owner = 'river'; }, {before: 'context_mismatch'});
  control('wrong-read', a => { a.rows[1].read_at = 3; }, {before: 'journal_horizon'});
  control('other-charge', (_, x) => { x.receipts[1].charged++; }, {before: 'cost_mismatch'});
  control('receipts-swapped', (_, x) => x.receipts.reverse(), {before: 'source_slot_mismatch'});
  control('tap-swapped', (_, x) => { x.submitted[0].tap = x.submitted[1].tap; }, {before: 'source_slot_mismatch'});
  control('partial-ledger', (_, x) => x.submitted.pop(), {before: 'journal_scope'});
  control('other-observation', (_, x) => { x.receipts[1].observed = ['0'.repeat(64)]; }, {before: 'receipt_mismatch'});
  control('other-source', a => { a.rows[0].suffix.source_pin_sha256 = '0'.repeat(64); }, {before: 'receipt_mismatch'});
  control('missing-close', (_, x) => { delete x.closed_pin; }, {before: 'fields'});
  control('missing-events', (_, x) => { delete x.events; }, {before: 'fields'});
  control('stale-close', (_, x) => x.events.pop(), {before: 'close_mismatch'});
  control('open', (_, x) => { x.closed_pin = null; }, {after: 'component_unknown', source: 'open'});
  control('partial-commit', (_, x) => x.events.pop(),
          {reclose: true, after: 'component_unknown', source: 'incomplete'});
  control('cross-slot', (_, x) => { x.events[5].destination = x.events[8].key; },
          {reclose: true, after: 'component_unknown', source: 'wrong_delivery'});
  // ACK before report and start before commit preserve both local orders.
  control('early-ack', (_, x) => x.events.splice(6, 0, ...x.events.splice(8, 1)),
          {reclose: true, after: 'source_order'});
  control('early-start', (_, x) => x.events.splice(7, 0, ...x.events.splice(8, 3)),
          {reclose: true, after: 'source_order'});
  control('late-retry', (_, x) => x.events.splice(11, 0, {...x.events[5]}), {reclose: true});
  // With 'original' these three cases form a 2x2 check at fixed JA, E
  // and 16 source events. Preserve the order of the reports and commits.
  // A valid retry to west's own slot cannot stand in for east's delivery.
  for (const [name, deferCommit, retryWest] of [
    ['west-commit-after-east-report', true, false],
    ['retry-instead-of-east', false, true],
    ['retry-instead-of-east-overlap', true, true],
  ]) {
    const result = control(name, (_, x) => {
      const e = x.events;
      assert.equal(e.length, 16);
      assert.deepEqual([5, 7, 13, 14, 15].map(i => e[i].kind),
                       ['delivery', 'commit', 'delivery', 'report', 'commit']);
      assert.notEqual(e[5].key, e[13].key);
      if (retryWest) e[13] = {...e[5]};
      if (deferCommit) {
        const [westCommit] = e.splice(7, 1);
        e.splice(14, 0, westCommit);  // after east's report, before east's commit
      }
    }, retryWest
      ? {reclose: true, after: 'component_unknown', source: 'delivery_unfixed'}
      : {reclose: true, after: 'source_order'});
    assert.equal(result.stage, retryWest ? 'replay' : 'composition', name);
    assert.equal(result.redelivery.outcome, retryWest ? 'unknown' : 'matched', name);
    if (retryWest) assert.equal(result.redelivery.event, deferCommit ? 13 : 14, name);
  }
  // Remove the report and commit for just one slot, retaining both deliveries
  // and the other slot's full history. Reclose JX independently of JA.
  const partial = ['west', 'east'].map((slot, i) => ['matched', 'open'].map(attempt => {
    const name = `missing-${slot}-report-ja-${attempt}`;
    const result = control(name, (a, x) => {
      if (attempt === 'open') a.closed_at = null;
      const removed = x.events.splice(8 * i + 6, 2);
      assert.deepEqual(removed.map(e => e.kind), ['report', 'commit'], name);
      assert.ok(removed.every(e => e.key === x.receipts[i].key), name);
    }, {reclose: true, after: 'component_unknown', source: 'incomplete', attempt});
    assert.equal(result.stage, 'replay', name);
    assert.equal(result.redelivery.outcome, 'unknown', name);
    const post = readFileSync(join(folder, 'APPROVAL.json'));
    assert.equal(sha(post), result.approval_sha256, name);
    assert.equal(result.redelivery.journal_blake3, JSON.parse(post).redelivery.blake3, name);
    return result;
  }));
  const [[west, westOpen], [east, eastOpen]] = partial;
  // Hold one journal constant and compare its complete native response.
  for (const [closed, open] of partial) {
    assert.deepEqual(closed.attempts, original.attempts);
    assert.deepEqual(closed.redelivery, open.redelivery);
  }
  assert.deepEqual(westOpen.attempts, eastOpen.attempts);
  assert.notEqual(west.redelivery.journal_blake3, east.redelivery.journal_blake3);
  if (detailed) {
    const replayCalls = calls.filter(call => call.mode === 'replay');
    assert.deepEqual(replays.map(r => [r.name, r.approval, r.reason ?? r.outcome]),
                     replayCalls.map(r => [r.name, r.approval, r.result]));
  }
  console.log(JSON.stringify({count: calls.length, calls, replays}));
} finally {
  rmSync(folder, {recursive: true});
}
