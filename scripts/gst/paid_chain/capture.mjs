// Node 24 from the GST checkout: node /path/to/capture.mjs NEW_OUTPUT
// A synthetic source, actual GST acquisition and single-policy replay. No Verum
// executable, no installed pins, no proof of payment, wall time or source identity.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { dirname, resolve, sep } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.equal(process.argv.length, 3, 'usage: node capture.mjs NEW_OUTPUT');
const out = resolve(process.argv[2]);
const gst = realpathSync(process.cwd());
const parent = realpathSync(dirname(out));
assert.ok(parent !== gst && !parent.startsWith(gst + sep), 'output must be outside GST');
const load = (name) => import(pathToFileURL(resolve(gst, name)).href);
const { replayEvent, planEvent } = await load('packages/engine/src/event-acquisition.ts');
const { acquireEventDistinctions } = await load('packages/engine/src/event-session.ts');
const { traceDistinctions } = await load('packages/engine/src/prose-distinction.ts');
const { preflight, preflightNext, declaredSlot } =
  await load('docs/verification/integration/paid-prior.mjs');
const J = JSON.stringify;
const H = (x) => createHash('sha256').update(x).digest('hex');
const bytes = (v) => Buffer.from(J(v));
const save = (folder, name, value) => {
  const path = resolve(folder, name + '.json');
  const data = bytes(value);
  writeFileSync(path, data, { flag: 'wx' });
  assert.deepEqual(readFileSync(path), data);
  return H(data);
};

// Public paid-next-prior fixture, without any journal or future source reply.
const history = ['Alma fit here. Who fit here? Alma.', 'Bo fit here. Who fit here? Note. Bo.']
  .map((text, i) => ({ owner: 'h' + i, text }));
const question = 'Who fit here?';
const target = { owner: 't', text: 'Ivy IVY fit Ivy now here.', question };
const offers = ['D fit E now here.', 'R T fit here.'].map((text, i) => ({
  id: 'p' + i, owner: 'o' + i, text, question, cost: i + 1, available: true,
}));
const session = { offers, budget: 3, journal: [] };
const frames = offers.map(({ id: probe, owner, text }) => ({
  probe, owner, prefix: text + ' ' + question, questionStart: text.length + 1,
  expected: { before: 'Note. ', after: '.' }, tail: 'exact',
}));
const request = { history, target, session, synthesize: true, frames };
const rawRequest = bytes(request);
mkdirSync(out);
const requestSha = save(out, 'request', request);
const work = 2_000_000;
function trace(journal) {
  const run = traceDistinctions(history, target, work,
    { session: { ...session, journal }, bind: H, locateReplies: true }, false, true);
  assert.equal(run.status, 'complete');
  assert.equal(run.result.acquisition?.errorAt, null);
  return run.result;
}
function table(a) {
  return { session: a.session, budget: a.budget, probes: a.planProbes, worlds: a.worlds };
}
const initial = trace([]).acquisition;
const canonical = planEvent(table(initial));
const plan = JSON.parse(canonical);
assert.deepEqual(table(initial), plan);
const planSha = save(out, 'plan', plan);
assert.equal(planSha, H(canonical));
save(out, 'approved', { request_sha256: requestSha, plan_sha256: planSha, policy: 'single' });

const replay = (log) => replayEvent(plan, log, undefined, 'single');
const original = plan.worlds.map((w) => w.id);
const indices = (live, roster) => live.map((id) => {
  const i = roster.indexOf(id);
  assert.ok(i >= 0, 'unexpected live world');
  return i;
});
const names = [['first', 'one'], ['second', 'two']];
async function capture(name, channel) {
  const folder = resolve(out, name);
  mkdirSync(folder);
  const forecast = [], audits = [], journal = [], observed = [], log = [], records = [];
  const pins = { plan_sha256: planSha };
  let reads = 0;
  const actual = await acquireEventDistinctions(history, target, session, work, {
    bind: H,
    async publish(p) {
      const i = forecast.length;
      assert.ok(i < 2);
      assert.equal(i, reads);
      assert.equal(i, journal.length);
      assert.equal(H(planEvent(plan)), planSha);
      const before = replay(log);
      assert.equal(before.status, 'planned');
      assert.equal(before.errorAt, null);
      const { probe, cost, commitment } = before.next;
      const c = plan.probes.findIndex((v) => v.id === probe);
      assert.ok(c >= 0);
      const tuple = [commitment, [...observed]];
      const pin = H(J(tuple));
      const predictions = indices(before.active, original).map((n) => {
        const w = plan.worlds[n];
        return { world: w.id, observation: w.predictions[c], decision: w.decision };
      });
      assert.deepEqual(p, { session: plan.session, pin, probe, cost, predictions });
      const audit = i ? preflightNext(p, rawRequest, requestSha, bytes(journal), observed)
                      : preflight(p, rawRequest, requestSha);
      assert.equal(audit.status, 'projected', audit.reason);
      assert.equal(save(folder, 'pin' + (i + 1), tuple), pin);
      const [key] = names[i];
      pins[key + '_sha256'] = save(folder, key, p);
      save(folder, 'prior' + (i + 1), audit.projection);
      forecast.push(structuredClone(p));
      audits.push(audit.projection);
      return pin;
    },
    async read(offer, pin) {
      const i = reads;
      assert.equal(forecast.length, i + 1);
      assert.equal(journal.length, i);
      assert.deepEqual(offer, offers.find((o) => o.id === forecast[i].probe));
      assert.equal(pin, forecast[i].pin);
      reads++;
      return channel(i);
    },
    async record(row) {
      const i = journal.length;
      assert.equal(reads, i + 1);
      const p = forecast[i];
      assert.equal(row.probe, p.probe);
      assert.equal(row.pin, p.pin);
      const receipt = H(J([row.pin, row.probe, row.reply]));
      const nextLog = [...journal, structuredClone(row)];
      const check = trace(nextLog);
      const a = check.acquisition;
      assert.deepEqual(table(a), plan);
      assert.deepEqual(a.observed, [...observed, receipt]);
      assert.equal(check.measurements[i], 'measured');
      const slot = declaredSlot(audits[i].goal, row.reply);
      assert.equal(slot.status, 'inside-frame');
      const { start, end } = slot;
      assert.deepEqual(check.rawSites[i], { probe: p.probe, start, end });
      const word = row.reply.slice(start, end);
      assert.match(word, /^[a-zA-Z]+$/);
      const signal = J([word.toLowerCase()]);
      assert.ok(audits[i].goal.readers.every((r) => r.allowed.includes(signal)));
      const before = replay(log);
      const entry = { probe: p.probe, commitment: before.next.commitment, observation: signal };
      const after = replay([...log, entry]);
      assert.equal(after.errorAt, null);
      assert.deepEqual(after.steps, a.steps);
      assert.deepEqual(after.active, a.active);
      assert.equal(after.remaining, a.remaining);
      assert.equal(after.status, a.status);
      const survivors = indices(after.active, before.active);
      assert.deepEqual(survivors, p.predictions.flatMap((r, k) =>
        r.observation === signal ? [k] : []));
      const record = { kind: 'measured', reply: row.reply, observed: receipt, signal, survivors };
      const key = names[i][1];
      pins[key + '_sha256'] = save(folder, key, record);
      save(folder, 'journal' + (i + 1), nextLog);
      records.push(record);
      journal.push(nextLog[i]);
      observed.push(receipt);
      log.push(entry);
    },
  }, { synthesize: true });
  assert.equal(actual.status, 'complete');
  assert.equal(reads, 2);
  assert.deepEqual(actual.journal, journal);
  const a = actual.result.acquisition;
  const final = replay(log);
  assert.equal(final.status, 'determined');
  assert.equal(final.decisions.length, 1);
  assert.deepEqual(final.steps, a.steps);
  assert.deepEqual(final.decisions, a.decisions);
  assert.deepEqual(a.observed, observed);
  assert.deepEqual(bytes(request), rawRequest);
  const expected = {
    first_active: indices(final.steps[0].active, original),
    active: indices(final.active, original),
    remaining: final.remaining, recorded: final.steps.length, status: final.steps[1].status,
  };
  assert.deepEqual(expected, { first_active: [0, 2, 3], active: [2, 3],
                               remaining: 0, recorded: 2, status: 'observed' });
  assert.deepEqual(records[1].survivors, [1, 2]);
  save(folder, 'expected', expected);
  save(folder, 'journal', journal);
  save(folder, 'pins', pins);
  save(folder, 'replay', { policy: 'single', log, observed, final });
  const [first, second] = forecast;
  const [one, two] = records;
  return { fields: { first, one, second, two }, journal, observed, log, expected };
}

const upper = await capture('upper', (i) => i === 0 ? 'Note. D.' : 'Note. R.');
const lower = await capture('lower', (i) => i === 0 ? 'Note. d.' : 'Note. R.');
const a = upper.fields, b = lower.fields;
assert.deepEqual(a.first, b.first);
assert.deepEqual(upper.log, lower.log); // replayEvent itself only sees the projected key.
assert.deepEqual(a.second.predictions, b.second.predictions);
assert.notEqual(a.one.observed, b.one.observed);
assert.notEqual(a.second.pin, b.second.pin);
assert.notEqual(a.two.observed, b.two.observed);
assert.deepEqual(upper.expected, lower.expected);

// Keep all five inputs independently hashable. Each expected reason is for a
// re-pinned mutation, so the test reaches the consistency check inside verify.
const controls = resolve(out, 'controls');
mkdirSync(controls);
function negative(name, fields, reason, step, row) {
  const folder = resolve(controls, name);
  mkdirSync(folder);
  const pins = { plan_sha256: planSha };
  for (const key of ['first', 'one', 'second', 'two'])
    pins[key + '_sha256'] = save(folder, key, fields[key]);
  save(folder, 'pins', pins);
  save(folder, 'expected', { outcome: 'unknown', reason, step, ...(row === undefined ? {} : { row }) });
}
function rejected(second, journal, observed, reason) {
  const check = preflightNext(second, rawRequest, requestSha, bytes(journal.slice(0, 1)),
                              observed.slice(0, 1));
  assert.equal(check.status, 'unsupported');
  assert.equal(check.reason, reason);
}
rejected(a.second, lower.journal, upper.observed, 'receipt-pin');
negative('raw', { ...a, one: { ...a.one, reply: b.one.reply } }, 'receipt_mismatch', 0);
rejected(a.second, lower.journal, lower.observed, 'publication-mismatch');
negative('splice', { ...a, one: b.one }, 'pin_mismatch', 1);
const reordered = structuredClone(a.second);
const rows = reordered.predictions;
assert.equal(rows[1].observation, rows[2].observation);
assert.equal(rows[1].decision, rows[2].decision);
assert.notEqual(rows[1].world, rows[2].world);
[rows[1], rows[2]] = [rows[2], rows[1]];
rejected(reordered, upper.journal, upper.observed, 'publication-mismatch');
negative('order', { ...a, second: reordered }, 'forecast_row_mismatch', 1, 1);

// Local indices are a client-side encoding. GST asserts the ordered world IDs.
const final = replay(upper.log);
const published = a.second.predictions.map((r) => r.world);
for (const [name, survivors] of [['local', [...a.two.survivors].reverse()],
                                  ['global', upper.expected.active]]) {
  assert.notDeepEqual(survivors.map((j) => published[j]), final.active);
  negative(name, { ...a, two: { ...a.two, survivors } }, 'survivors_mismatch', 1);
}
process.stdout.write(J({ request_sha256: requestSha, plan_sha256: planSha, policy: 'single',
                         cases: ['upper', 'lower'], controls: ['raw', 'splice', 'order', 'local', 'global'] }) + '\n');
