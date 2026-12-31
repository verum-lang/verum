// Run from the GST root with Node 24 and GST's pinned @noble/hashes.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { CaptureError, verifyTrial } from './trial.mjs';
import {
  closeSync,
  fstatSync,
  mkdirSync,
  openSync,
  readFileSync,
  readSync,
  writeFileSync,
} from 'node:fs';
import { resolve, dirname } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
const { blake3 } = await import(
  pathToFileURL(
    resolve('node_modules/.pnpm/@noble+hashes@2.4.0/node_modules/@noble/hashes/blake3.js'),
  )
);
const B = dirname(fileURLToPath(import.meta.url));
const exe = resolve(B, 'paid-replay');
const load = (f) => JSON.parse(readFileSync(f, 'utf8'));
const write = (p, v) => writeFileSync(p, v, { flag: 'wx' });
const identity = load(resolve(B, 'prior.json'));
const enc = (x) => Buffer.from(JSON.stringify(x) + '\n');
const hash = (x) => Buffer.from(blake3(x)).toString('hex');
const [inputs, out] = process.argv.slice(2);
function readInput(dir, name, limit = 1024 * 1024) {
  const fd = openSync(resolve(dir, name), 'r');
  try {
    const info = fstatSync(fd);
    if (!info.isFile()) throw new CaptureError('invalid_input');
    if (info.size > limit) throw new CaptureError('resource_exhausted');
    const buf = Buffer.alloc(info.size + 1);
    let used = 0;
    while (used < buf.length) {
      const n = readSync(fd, buf, used, buf.length - used);
      if (!n) break;
      used += n;
    }
    if (used !== info.size) throw new CaptureError('changed_input');
    return buf.subarray(0, used);
  } finally {
    closeSync(fd);
  }
}

const captures = {};
// Complete the whole admission pass before constructing a single request.
// All subsequent work uses these same bytes, with no second read of the trial.
for (const name of ['F', 'FF', 'X', 'D']) {
  try {
    const dir = resolve(inputs, name);
    const rawP = readInput(dir, 'P.json');
    const P = JSON.parse(rawP);
    const pin = readInput(dir, 'PPIN', 66).toString('utf8').trim();
    const wire = readInput(dir, 'trial.json');
    const t = JSON.parse(wire);
    if (hash(rawP) !== pin || !enc(P).equals(rawP)) throw new CaptureError('prior_bytes');
    if (P.profile !== identity.profile || P.checker !== identity.checker) {
      throw new CaptureError('identity_mismatch');
    }
    verifyTrial(P, pin, t, {
      ...load(resolve(B, 'approved', name + '.receipt.json')),
      publication: load(resolve(B, 'approved', name + '.publication.json')),
    });
    if (!enc(t).equals(wire)) throw new CaptureError('trial_encoding');
    captures[name] = { P, pin, t };
  } catch (error) {
    const reason =
      error instanceof CaptureError
        ? error.reason
        : error.code === 'ENOENT'
          ? 'missing_input'
          : 'malformed_input';
    process.stderr.write(enc({ outcome: 'unknown', phase: 'capture', case: name, reason }));
    process.exitCode = 2;
    break;
  }
}
if (!process.exitCode) review();

function review() {
  mkdirSync(out, { recursive: true });
  const results = {};
  const vector = {};
  for (const [name, { P, pin, t }] of Object.entries(captures)) {
    const c = P.context,
      reply = t.entry.reply,
      src = t.origin.text;
    assert.match(reply, /^Pause\. [A-Z]\.$/);
    const address = { start: src.length - 2, end: src.length - 1 };
    const signal = JSON.stringify([reply.at(-2).toLowerCase()]);
    const suffix = {
      context: c,
      source_blake3: hash(Buffer.from(src)),
      rule: 'ascii-lower-word-json/1',
      raw_utf16: t.raw,
      frame: P.goal.expected,
      observed_sha256: t.observed,
      source_pin_sha256: t.sourcePin,
      observation_utf16: address,
      signal,
    };
    const A = { ...identity, suffix, goal: { prior_blake3: pin } };
    const E = {
      context: c,
      record: { kind: 'received', reply },
      raw_bytes: t.raw,
      observation_bytes: address,
      signal,
    };
    vector[name] = JSON.parse(JSON.stringify({ P, A, E, src, t }));
  }
  assert.deepEqual(vector.X.P, vector.F.P);
  assert.deepEqual(vector.D.P, vector.F.P);
  function test(name, v, status, reason = null, opts = {}) {
    assert(!Object.hasOwn(results, name));
    const dir = resolve(out, name);
    mkdirSync(dir);
    const { P, A, E, src } = structuredClone(v);
    const p = opts.p ?? enc(P);
    const pp = opts.pp ?? hash(p);
    if (!opts.noLink) A.goal.prior_blake3 = pp;
    const a = enc(A),
      e = opts.e ?? enc(E);
    for (const [k, data] of Object.entries({
      'P.json': p,
      'A.json': a,
      'E.json': e,
      SOURCE: src,
      PPIN: pp + '\n',
      PIN: hash(a) + '\n',
    }))
      write(resolve(dir, k), data);
    const r = spawnSync(exe, ['--replay', 'prior', 'P.json', pp, 'A.json', hash(a), 'SOURCE'], {
      input: e,
      cwd: dir,
      timeout: 5000,
    });
    assert.equal(r.stderr.length, 0, name);
    const reply = JSON.parse(r.stdout);
    const why = name + ' ' + r.stdout.toString();
    assert.equal(reply.outcome, status, why);
    assert.equal(reply.reason ?? null, reason, why);
    assert.equal(r.status, status === 'unknown' ? 1 : 0, why);
    assert.equal(reply.profile, identity.profile);
    assert.equal(reply.checker, identity.checker);
    assert.equal(reply.decision, null);
    assert.equal(reply.payment, 'not_checked');
    assert.equal(reply.execution, 'not_checked');
    if (p.length <= 1024 * 1024) assert.equal(reply.prior_blake3, hash(p));
    if (opts.early) assert(!('evidence_blake3' in reply));
    if (status !== 'unknown') {
      assert.equal(reply.source_blake3, hash(Buffer.from(src)));
      assert.equal(reply.approval_blake3, hash(a));
      assert.equal(reply.evidence_blake3, hash(e));
      assert.equal(reply.projection, 'checked');
      assert.equal(reply.source_binding, 'checked');
    }
    if (status !== 'measured')
      for (const key of ['survivors', 'sites', 'signal']) assert(!(key in reply));
    if (status === 'unknown') assert(!('prediction_status' in reply));
    results[name] = { exit: r.status, reply };
    write(resolve(dir, 'reply.json'), r.stdout);
    return reply;
  }
  for (const [name, v] of Object.entries(vector)) {
    const y = test(name, v, name === 'X' ? 'unmeasured' : 'measured');
    assert.equal(y.outcome, v.t.measurements[0]);
    if (name === 'X') {
      assert.equal(y.prediction_status, 'unchanged');
      assert.equal(y.basis, 'no_copy');
      assert.deepEqual(
        v.t.active,
        v.P.predictions.map((p) => p.id),
      );
    } else {
      assert.equal(y.signal, v.t.measured[0].signal);
      assert.equal(y.prediction_status, name === 'D' ? 'consistent' : 'all_refuted');
      assert.deepEqual(
        y.survivors.map((i) => v.P.predictions[i].id),
        v.t.active,
      );
      const indices = name === 'FF' ? [1, 2] : name === 'F' ? [1] : [0];
      assert.deepEqual(
        y.sites,
        indices.map((index) => ({ index, ...v.t.candidates[index].address })),
      );
    }
  }
  for (const name of ['D', 'F', 'FF', 'X']) {
    for (let j = 0; j < 2; j++) {
      const partial = structuredClone(vector[name]);
      partial.P.goal.readers[j].allowed.pop();
      assert.equal(test(name + '-omit-F-' + j, partial, 'unknown', 'incomplete_domain').reader, j);
    }
  }
  const mutations = [
    ['omit-site', 'invalid_inventory', (v) => v.P.goal.candidates.splice(1, 1)],
    [
      'swap-address',
      'invalid_inventory',
      (v) => (v.P.goal.candidates[1].address = { ...v.P.goal.candidates[2].address }),
    ],
    ['invert', 'prediction_id', (v) => v.P.predictions.reverse()],
    ['remove', 'prediction_count', (v) => v.P.predictions.pop()],
    ['foreign', 'invalid_prediction', (v) => (v.P.predictions[1].signal = '["x"]')],
    ['extra', 'invalid_domain', (v) => v.P.goal.readers[1].allowed.push('["x"]')],
    ['missing', 'missing_menu', (v) => (v.P.goal.readers[1].allowed = null)],
    ['open', 'open', (v) => (v.P.goal.scope = 'open')],
    ['universal', 'unsupported', (v) => (v.P.goal.scope = 'universal')],
    ['context', 'prior_context_mismatch', (v) => (v.P.context.owner += 'x'), { early: true }],
    ['move', 'observation_mismatch', (v) => (v.E.observation_bytes = { start: 2, end: 3 })],
    ['source', 'source_mismatch', (v) => (v.src += ' '), { early: true }],
    ['checker', 'checker_mismatch', (v) => (v.P.checker = 'f'.repeat(64)), { early: true }],
    ['profile', 'profile_mismatch', (v) => (v.P.profile = 'verum-paid-readers/1'), { early: true }],
  ];
  for (const [name, reason, mutate, options] of mutations) {
    const v = structuredClone(vector.FF);
    mutate(v);
    test(name, v, 'unknown', reason, options);
  }
  const changed = structuredClone(vector.F);
  changed.P.predictions[0].signal = '["f"]';
  test('prediction-after-reply', changed, 'unknown', 'prior_mismatch', {
    pp: hash(enc(vector.F.P)),
    early: true,
  });
  test('replace-prior', changed, 'unknown', 'prior_link_mismatch', { noLink: true, early: true });
  const answer = test('alternate-forecast', changed, 'measured');
  assert.deepEqual(answer.survivors, [0]);
  assert.equal(answer.prediction_status, 'consistent');
  test('oversize', vector.F, 'unknown', 'resource_exhausted', {
    e: Buffer.alloc(1024 * 1024 + 1, 32),
  });
  test('malformed-prior', vector.F, 'unknown', 'malformed', {
    p: Buffer.from('{"profile":1,'),
    early: true,
  });
  test('double-predictions', vector.F, 'unknown', 'malformed', {
    p: Buffer.from(
      JSON.stringify(vector.F.P).replace('"predictions":', '"predictions":[],"predictions":'),
    ),
    early: true,
  });
  test('replaced-source-approval', { ...vector.F, A: vector.D.A }, 'unknown', 'source_mismatch', {
    early: true,
  });
  test('over-limit-prior', vector.F, 'unknown', 'resource_exhausted', {
    p: Buffer.alloc(1024 * 1024 + 1, 32),
    early: true,
  });
  process.stdout.write(enc(results));
}
