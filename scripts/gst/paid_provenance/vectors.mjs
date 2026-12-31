// Node 24, GST root, no Verum invocation. Capture the actual publication
// before acknowledgment. All candidate answers are outside this test.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { dirname, resolve, sep } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.equal(process.argv.length, 5, 'usage: node vectors.mjs identity.json NEW_OUTPUT /path/to/blake3.js');
const [identity, destination, hashModule] = process.argv.slice(2);
const load = (name) => import(pathToFileURL(resolve(name)).href);
const { blake3 } = await load(hashModule);
const { acquireEventDistinctions } = await load('packages/engine/src/event-session.ts');
const { traceDistinctions, eventProjection } = await load('packages/engine/src/prose-distinction.ts');
const { eventScene, executeEvent } = await load('packages/engine/src/prose-events.ts');
const { metered } = await load('packages/engine/src/prose-syntax.ts');
const { domainPaths } = await load('docs/verification/integration/paid-domain-paths.mjs');
const header = JSON.parse(readFileSync(identity, 'utf8'));
assert.deepEqual(Object.keys(header).sort(), ['checker', 'profile']);
assert.equal(header.profile, 'verum-paid-contact-provenance/1');
assert.match(header.checker, /^[0-9a-f]{64}$/);
const gst = realpathSync(process.cwd()), out = resolve(destination);
const parent = realpathSync(dirname(out));
assert.ok(parent !== gst && !parent.startsWith(gst + sep), 'write outside GST');
const J = JSON.stringify;
const H = (s) => createHash('sha256').update(s).digest('hex');
const B = (s) => Buffer.from(blake3(s)).toString('hex');
const sorted = (v) => Array.isArray(v) ? v.map(sorted) : v && typeof v === 'object'
  ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, sorted(v[k])])) : v;
const encode = (v) => Buffer.from(J(sorted(v)));
const span = (start, end) => ({ start, end });
const save = (dir, name, data) => writeFileSync(resolve(dir, name), data, { flag: 'wx' });
const history = ['Nora ships. Who ships? Nora.', 'Ari ships. Who ships? Wait. Ari.']
  .map((text, i) => ({ owner: String(i), text }));
const question = 'Who ships?';
const target = { owner: 'target', text: 'Ola oLA ships.', question };
const work = 200000;
const facts = {
  two: 'Kira Sol ships. Sol! SOL? Sol. Later? Sol.',
  unreachable: 'Kira Leo ships. Sol! SOL? Sol. Later? Sol.',
  before: 'Kira Sol ships. Hold! Meadow.',
  after: 'Kira Sol ships. Hold? Meadow.',
};
async function capture(fact) {
  const offer = { id: 's', owner: 'port', text: fact, question, cost: 3, available: true };
  const session = { offers: [offer], budget: 3, journal: [] };
  const request = { history, target, session, synthesize: true };
  const scan = traceDistinctions(history, target, work, { session, bind: H }, false, true);
  assert.equal(scan.status, 'complete');
  const stop = Symbol('stop before ACK');
  let prior, rules;
  await assert.rejects(acquireEventDistinctions(history, target, session, work, {
    bind: H,
    async publish(publication) {
      assert.equal(prior, undefined);
      const paths = domainPaths(publication, scan, request);
      assert.equal(paths.status, 'projected', paths.reason);
      const { pin, probe } = publication;
      const context = { pin, probe, owner: offer.owner, fact, question,
                        question_start: fact.length + 1, synthesize: true };
      const expected = { before: 'Wait. ', after: '.' };
      prior = { context, expected, ...paths.projection };
      const { support, ...roster } = prior;
      const programs = prior.predictions.map(({ id }, i) => {
        const [family, rule, path] = JSON.parse(id);
        const { cue, view } = scan.result.families[family];
        assert.equal(cue, view.cue);
        assert.ok(view.before.includes(rule));
        assert.ok(view.runs[rule].paths[path]);
        assert.equal(support[i].id, id);
        return { id, cue, rule_json: J(view.model.programs[rule]) };
      });
      rules = { ...roster, programs };
      throw stop;
    },
    async read() { assert.fail('unexpected read'); },
    async record() { assert.fail('unexpected record'); },
  }, { synthesize: true }), (e) => e === stop);
  return { prior, rules };
}

const plans = {}, reviewed = {};
for (const [name, fact] of Object.entries(facts)) {
  const trial = await capture(fact);
  reviewed[fact] = trial.prior;
  plans[name] = trial;
}
// The commitment of the external GST integration test is read only after
// the independent captures, never used to fill in a missing field.
const integration = readFileSync('docs/verification/integration/replay_paid_domain.py', 'utf8');
const approved = /^REGISTERED = "([0-9a-f]{64})"/m.exec(integration)?.[1];
assert.match(approved, /^[0-9a-f]{64}$/);
assert.equal(H(encode(reviewed)), approved);
const two = plans.two;
assert.deepEqual(two.prior.support[0].sites, [span(5, 8)]);
assert.deepEqual(two.prior.copies.filter((c) => c.signal === '["sol"]').map((c) => c.address),
                 [span(5, 8), span(16, 19)]);
assert.equal(two.prior.prefix_end, 21);
assert.equal(two.rules.programs[0].cue, J(['?', 'who', 1]));
assert.deepEqual(JSON.parse(two.rules.programs[0].rule_json),
                 { pivot: 0, offset: -1, width: 1, via: null });
assert.deepEqual(JSON.parse(two.rules.programs[1].rule_json),
                 { pivot: 0, edge: 0, offset: 0, width: 1, via: null });

mkdirSync(out);
save(out, 'reviewed.json', encode(reviewed));
const manifest = {};
function issue(name, { prior, rules }, fields = {}, options = {}) {
  const dir = resolve(out, name);
  mkdirSync(dir);
  const p = encode({ ...header, ...prior }), r = encode({ ...header, ...rules });
  const ppin = options.ppin ?? B(p), rpin = options.rpin ?? B(r);
  save(dir, 'P.json', p);
  save(dir, 'PPIN', ppin + '\n');
  save(dir, 'RULES.json', r);
  save(dir, 'RULES_PIN', rpin + '\n');
  const stage = options.stage ?? 'verify';
  const ok = !fields.reason;
  const expected = {
    ...header, stage, prior_blake3: B(p), ...(stage === 'prior' ? {} : { rules_blake3: B(r) }),
    decision: null, execution: 'not_checked', payment: 'not_checked', projection: 'not_checked',
    ...(ok ? { outcome: 'matched', prefix_end: prior.prefix_end, copies: prior.copies.length,
                support: prior.support.map(({ id, sites }, i) =>
                  ({ id, signal: prior.predictions[i].signal, sites })) }
           : { outcome: 'unknown', ...fields }),
  };
  save(dir, 'expected.json', encode(expected));
  manifest[name] = { rc: ok ? 0 : 1, expected };
}
for (const [name, trial] of Object.entries(plans)) issue(name, trial);
const mutate = (change) => {
  const prior = structuredClone(two.prior), rules = structuredClone(two.rules);
  change(prior, rules);
  return { prior, rules };
};
const moved = mutate((p) => { p.support[0].sites = [span(16, 19)]; });
issue('moved', moved, { reason: 'support_mismatch', prediction: 0 });
assert.notEqual(manifest.moved.expected.prior_blake3, manifest.two.expected.prior_blake3);
assert.equal(manifest.moved.expected.rules_blake3, manifest.two.expected.rules_blake3);
issue('stale-prior', moved, { reason: 'approval_mismatch' },
      { ppin: manifest.two.expected.prior_blake3, stage: 'prior' });
issue('extra', mutate((p) => p.support[0].sites.push(span(16, 19))),
      { reason: 'support_mismatch', prediction: 0 });
issue('empty', mutate((p) => { p.support[0].sites = []; }),
      { reason: 'invalid_support', prediction: 0 });
issue('past-cut', mutate((p) => { p.support[0].sites = [span(26, 29)]; }),
      { reason: 'invalid_support', prediction: 0 });
issue('early-cut', mutate((p) => { p.prefix_end = 16; p.copies.pop(); }),
      { reason: 'plan_mismatch' }, { stage: 'binding' });
issue('false-boundary', mutate((p, r) => { p.prefix_end = r.prefix_end = 16; }),
      { reason: 'prefix_end_mismatch' });
issue('missing-copy', mutate((p, r) => { p.copies.pop(); r.copies.pop(); }),
      { reason: 'invalid_inventory' });
issue('bad-cue', mutate((_, r) => { r.programs[0].cue = J(['?', 'ships', 1]); }),
      { reason: 'cue_mismatch', prediction: 0 });
issue('swapped-programs', mutate((_, r) => { r.programs.reverse(); }),
      { reason: 'invalid_roster' });
const rule = (value) => mutate((_, r) => { r.programs[0].rule_json = value; });
const different = rule(two.rules.programs[1].rule_json);
issue('stale-rule', different, { reason: 'approval_mismatch' },
      { rpin: manifest.two.expected.rules_blake3, stage: 'rules' });
issue('wrong-rule', different, { reason: 'support_mismatch', prediction: 0 });
for (const [name, payload] of [
  ['bridge', { pivot: 0, offset: -1, width: 1, via: { marker: 'sol', key: { literal: 'sol' }, shift: 1 } }],
  ['cue-only', { pivot: null, offset: -1, width: 1, via: null, cue: 'ships' }],
  ['wide', { pivot: 0, offset: -1, width: 2, via: null }],
  ['null-edge', { pivot: 0, offset: -1, width: 1, via: null, edge: null }],
]) issue(name, rule(J(payload)), { reason: 'unsupported' });
issue('duplicate-offset', rule('{"pivot":0,"offset":-1,"width":1,"via":null,"offset":-1}'),
      { reason: 'unsupported' });

// Independent finite countermodel, not a new GST publication. The real
// executeEvent returns one success AND an uncovered contact. The positive
// address alone cannot establish a complete program run.
const partialFact = 'Kira Sol ships. ships!';
const attempt = metered(work, (pay) => {
  const { scene } = eventProjection(eventScene({ text: partialFact, question }, pay), pay);
  return executeEvent(scene, JSON.parse(two.rules.programs[0].rule_json), pay);
});
assert.equal(attempt.status, 'complete');
assert.equal(attempt.result.uncovered, 1);
assert.deepEqual(attempt.result.paths.map((p) => p.source), [span(5, 8)]);
const partial = mutate((p, r) => {
  for (const t of [p, r]) {
    t.context.fact = partialFact;
    t.context.pin = H(J(['isolated-contact-countermodel', partialFact, question]));
    t.context.question_start = partialFact.length + 1;
    t.prefix_end = partialFact.length;
    t.copies = t.copies.slice(0, 2);
  }
});
issue('partial', partial, { reason: 'uncovered_contact', prediction: 0 });
save(out, 'expected.json', encode(manifest));
process.stdout.write(J({ registered_sha256: approved, count: Object.keys(manifest).length }) + '\n');
