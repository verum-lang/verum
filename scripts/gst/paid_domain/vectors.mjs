// Synthetic prior / source / journal controls. No candidate invocation or learning.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const args = process.argv.slice(2);
assert.equal(args.length, 3, 'usage: node vectors.mjs identity.json output /path/to/blake3.js');
const [identity, directory, modulePath] = args;
const { blake3 } = await import(pathToFileURL(resolve(modulePath)).href);
const { profile, checker } = JSON.parse(readFileSync(identity, 'utf8'));
assert.equal(profile, 'verum-paid-reader-domain/1');
assert.match(checker, /^[0-9a-f]{64}$/);
const encode = (record) => Buffer.from(JSON.stringify(record) + '\n');
const digest = (bytes) => Buffer.from(blake3(bytes)).toString('hex');
const sha = (items) => createHash('sha256').update(JSON.stringify(items)).digest('hex');
const span = (start, end) => ({ start, end });
const signal = (token) => JSON.stringify([token.toLowerCase()]);
const copy = (token, start) => ({ address: span(start, start + token.length), signal: signal(token) });
const store = (path, data) => writeFileSync(path, data, { flag: 'wx' });
const manifest = {};

// Positions here are independent expectations for the ASCII control, not
// computed by duplicating the checked scanner.
function register(mark) {
  const fact = 'Kira Sol ships. Hold' + mark + ' Meadow.';
  const question = 'Who ships?';
  const pin = sha(['synthetic-offer/1', fact, question, 'probe-b', 'b']);
  const context = { pin, probe: 'b', owner: 'probe-b', fact, question,
                    question_start: 30, synthesize: true };
  const copies = [copy('Kira', 0), copy('Sol', 5)];
  if (mark === '!') copies.push(copy('Hold', 16), copy('Meadow', 22));
  for (const { address: s, signal: key } of copies) {
    assert.equal(signal(fact.slice(s.start, s.end)), key);
  }
  return {
    profile, checker, context, prefix_end: mark === '!' ? 29 : 16,
    expected: { before: 'Wait. ', after: '.' }, copies,
    predictions: [{ id: 'relative', signal: signal('Sol') }, { id: 'edge', signal: signal('Kira') }],
    support: [{ id: 'relative', sites: [span(5, 8)] }, { id: 'edge', sites: [span(0, 4)] }],
  };
}

function issue(name, p, expected, token = 'MEADOW', alter = () => {}) {
  const folder = resolve(directory, name);
  mkdirSync(folder, { recursive: true });
  const save = (file, data) => store(resolve(folder, file), data);
  const prior = encode(p);
  const ppin = digest(prior);
  save('P.json', prior);
  save('PPIN', ppin + '\n');
  const context = p.context;
  const { pin, probe, owner, fact, question, question_start, synthesize } = context;
  const reply = 'Wait. ' + token + '.';
  const text = fact + ' ' + question + reply;
  const source = Buffer.from(text, 'utf8');
  const observed = sha([pin, probe, reply]);
  const origin = sha(['gst.paid-source/1', observed, owner, text, question_start, synthesize]);
  assert.equal(text.slice(question_start, 40), question);
  assert.equal(text.slice(46, text.length - 1), token);
  const a = {
    profile, checker, goal: { prior_blake3: ppin },
    suffix: {
      context: structuredClone(context), source_blake3: digest(source),
      rule: 'ascii-lower-word-json/1', raw_utf16: span(40, text.length),
      frame: { before: 'Wait. ', after: '.' }, observed_sha256: observed,
      source_pin_sha256: origin, observation_utf16: span(46, text.length - 1), signal: signal(token),
    },
  };
  const e = {
    context: structuredClone(context), record: { kind: 'received', reply },
    raw_bytes: span(40, source.length), observation_bytes: span(46, source.length - 1),
    signal: signal(token),
  };
  alter(a, e);
  const approval = encode(a);
  save('A.json', approval);
  save('PIN', digest(approval) + '\n');
  save('SOURCE', source);
  save('E.json', encode(e));
  manifest[name] = { prior_blake3: ppin, approval_blake3: digest(approval),
    freeze: expected.stage === 'prior' ? expected : { outcome: 'frozen' },
    replay: expected,
  };
}

const unknown = (stage, reason) => ({ stage, reason, outcome: 'unknown' });
const rejected = (name, mark, reason, mutate) => {
  const p = register(mark);
  mutate(p);
  issue(name, p, unknown('prior', reason));
};
issue('hold-exclamation', register('!'), {
  outcome: 'measured', prediction_status: 'all_refuted', survivors: [],
  sites: [{ index: 3, start: 22, end: 28 }],
});
issue('hold-question', register('?'), {
  outcome: 'unmeasured', basis: 'no_copy', prediction_status: 'unchanged',
});
issue('sol', register('!'), {
  outcome: 'measured', prediction_status: 'consistent', survivors: [0],
  sites: [{ index: 1, start: 5, end: 8 }],
}, 'SOL');
issue('excluded-word', register('!'), {
  outcome: 'unmeasured', basis: 'no_copy', prediction_status: 'unchanged',
}, 'SHIPS');
rejected('omitted-copy', '!', 'invalid_inventory', (p) => { p.copies.pop(); });
rejected('shifted-copy', '!', 'invalid_inventory', (p) => { p.copies[3].address.start++; });
rejected('wrong-cut', '?', 'prefix_end_mismatch', (p) => { p.prefix_end = 21; });
rejected('include-question', '?', 'invalid_inventory', (p) => { p.copies.push(copy('Hold', 16)); });
rejected('include-later', '?', 'invalid_inventory', (p) => { p.copies.push(copy('Meadow', 22)); });
rejected('question-key', '!', 'invalid_inventory', (p) => { p.copies.splice(2, 0, copy('ships', 9)); });
rejected('wrong-support', '!', 'invalid_support', (p) => { p.support[0].sites = [span(22, 28)]; });
rejected('wrong-order', '!', 'invalid_roster', (p) => { p.support.reverse(); });
rejected('another-site', '!', 'unsupported', (p) => { p.expected.before = 'Kira. '; });
issue('wrong-link', register('!'), unknown('approval', 'prior_link_mismatch'), 'MEADOW',
  (a) => { a.goal.prior_blake3 = digest(encode(register('?'))); });
issue('shifted-reply', register('!'), unknown('evidence', 'observation_mismatch'), 'MEADOW',
  (_, e) => { e.observation_bytes.start++; });
issue('moved-into-fact', register('!'), unknown('evidence', 'observation_mismatch'), 'MEADOW',
  (a, e) => { a.suffix.observation_utf16 = span(22, 28); e.observation_bytes = span(22, 28); });
assert.equal(manifest.sol.prior_blake3, manifest['hold-exclamation'].prior_blake3);
assert.notEqual(manifest['hold-question'].prior_blake3, manifest['hold-exclamation'].prior_blake3);
store(resolve(directory, 'expected.json'), encode(manifest));
