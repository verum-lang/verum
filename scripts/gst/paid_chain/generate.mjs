// Independent synthetic oracle. The raw channels open only after publication.
// No imports from GST, Verum, or a candidate's previous output.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

assert.equal(process.argv.length, 3, 'usage: node generate.mjs OUTPUT');
const root = resolve(process.argv[2]);
const J = JSON.stringify;
const H = (text) => createHash('sha256').update(text, 'utf8').digest('hex');
const save = (dir, name, value) =>
  writeFileSync(resolve(dir, name + '.json'), J(value), { flag: 'wx' });
const key = (word) => J([word.toLowerCase()]);
const world = (id, decision, a, b) => ({ id, decision, predictions: [key(a), key(b)] });
const plan = {
  session: '0123456789abcdef'.repeat(4),
  budget: 3,
  probes: [{ id: 'a', cost: 1, available: true }, { id: 'b', cost: 2, available: true }],
  worlds: [world('w0', 'x', 'D', 'P'), world('w1', 'y', 'E', 'P'),
           world('w2', 'z', 'D', 'Q'), world('w3', 'z', 'D', 'Q')],
};
mkdirSync(root, { recursive: true });
save(root, 'plan', plan);
const fixed = readFileSync(resolve(root, 'plan.json'), 'utf8');
assert.equal(fixed, J(plan));

// These two probes have the same initial worst decision count (2), so
// the cheaper one goes first. A measured D leaves only x,z, separated by b.
function publish(folder, turn, active, prior) {
  const decisions = new Set(active.map((i) => plan.worlds[i].decision));
  const remaining = plan.budget - (prior ? plan.probes[0].cost : 0);
  const choices = plan.probes.map(({ id, available, cost }, j) => {
    const cells = new Map();
    for (const i of active) {
      const { decision, predictions } = plan.worlds[i];
      const signal = predictions[j];
      if (signal === null) return null;
      if (!cells.has(signal)) cells.set(signal, new Set());
      cells.get(signal).add(decision);
    }
    const worst = Math.max(...Array.from(cells.values(), (cell) => cell.size));
    if (!available || j < turn || cost > remaining || worst >= decisions.size) return null;
    return { id, cost, worst, j };
  }).filter(Boolean).sort((x, y) =>
    x.worst - y.worst || x.cost - y.cost || (x.id < y.id ? -1 : x.id > y.id ? 1 : 0));
  const { id: probe, cost, worst, j } = choices[0];
  assert.equal(j, turn);
  const prefix = prior ? [['a', prior.signal ?? null]] : [];
  const receipts = prior ? [prior.observed] : [];
  const commitment = '[' + fixed + ',' + J([prefix, probe, cost, worst]) + ']';
  const tuple = [commitment, receipts];
  const pin = H(J(tuple));
  save(folder, 'pin' + (turn + 1), tuple);
  const predictions = active.map((i) => {
    const w = plan.worlds[i];
    return { world: w.id, observation: w.predictions[turn], decision: w.decision };
  });
  const forecast = { session: plan.session, pin, probe, cost, predictions };
  save(folder, turn ? 'second' : 'first', forecast);
  assert.equal(H(readFileSync(resolve(folder, 'pin' + (turn + 1) + '.json'))), pin);
  return forecast;
}

function receive(forecast, read) {
  const token = read();
  if (token === undefined) return { kind: 'interrupted' };
  const reply = token === null || token === '' ? token : 'Wait. ' + token + '.';
  const observed = H(J([forecast.pin, forecast.probe, reply]));
  if (reply === null) return { kind: 'loss', observed };
  if (reply === '') return { kind: 'unmeasured', reply, observed };
  const signal = key(token);
  const survivors = forecast.predictions.flatMap((r, i) => r.observation === signal ? [i] : []);
  return { kind: 'measured', reply, observed, signal, survivors };
}

const cases = {};
function trial(name, read1, read2, first_active, active, status) {
  const folder = resolve(root, name);
  mkdirSync(folder, { recursive: true });
  const first = publish(folder, 0, [0, 1, 2, 3], null);
  const one = receive(first, read1);
  save(folder, 'one', one);
  const retained = one.survivors ?? [0, 1, 2, 3];
  assert.deepEqual(retained, first_active);
  const second = publish(folder, 1, retained, one);
  const two = receive(second, read2);
  save(folder, 'two', two);
  assert.deepEqual(two.survivors?.map((i) => first_active[i]) ?? first_active, active);
  const interrupted = two.kind === 'interrupted';
  const expected = { first_active, active, remaining: interrupted ? 2 : 0,
                     recorded: interrupted ? 1 : 2, status };
  save(folder, 'expected', expected);
  cases[name] = { first, one, second, two, expected };
}

const left = [0, 2, 3], all = [0, 1, 2, 3], both = [2, 3];
trial('upper', () => 'D', () => 'Q', left, both, 'observed');
trial('lower', () => 'd', () => 'Q', left, both, 'observed');
trial('interrupted', () => 'D', () => undefined, left, left, 'interrupted');
trial('second-loss', () => 'D', () => null, left, left, 'absent');
trial('second-empty', () => 'D', () => '', left, left, 'absent');
trial('first-loss', () => null, () => 'Q', all, both, 'observed');
trial('first-empty', () => '', () => 'Q', all, both, 'observed');
trial('refuted', () => 'D', () => 'R', left, [], 'refuted');
assert.deepEqual(cases.upper.first, cases.lower.first);
assert.deepEqual(cases.upper.second.predictions, cases.lower.second.predictions);
assert.deepEqual(cases.upper.two.survivors, [1, 2]);
assert.notEqual(cases.upper.second.pin, cases.lower.second.pin);
assert.notEqual(cases['first-loss'].second.pin, cases['first-empty'].second.pin);
assert.notEqual(cases['second-loss'].two.observed, cases['second-empty'].two.observed);
save(root, 'vectors', { plan, cases });
process.stdout.write(J({ plan_sha256: H(fixed), cases: Object.keys(cases) }) + '\n');
