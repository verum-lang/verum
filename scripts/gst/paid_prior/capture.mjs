// From the GST root: node /absolute/path/to/capture.mjs identity.json output
// Each trial's P and PPIN are stored before acknowledgment permits a read.
import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { publication, receipt, sha } from './trial.mjs';
import { capture, checkTrial } from './channel.mjs';

const args = process.argv.slice(2);
assert.ok(
  [2, 3].includes(args.length),
  'usage: node capture.mjs <identity.json> <output> [new-approvals]',
);
const [identity, output, approvals] = args;
if (approvals) mkdirSync(approvals);
const { profile, checker } = JSON.parse(readFileSync(identity, 'utf8'));
assert.equal(typeof profile, 'string');
assert.ok(profile.length);
assert.match(checker, /^[a-f0-9]{64}$/);
const noble = 'node_modules/.pnpm/@noble+hashes@2.4.0/node_modules/@noble/hashes/blake3.js';
const { blake3 } = await import(pathToFileURL(resolve(process.cwd(), noble)).href);
const encode = (object) => Buffer.from(JSON.stringify(object) + '\n', 'utf8');
const digest = (bytes) => Buffer.from(blake3(bytes)).toString('hex');
const store = (path, data) => writeFileSync(path, data, { flag: 'wx', flush: true });

// No access to the held suffix or trial label. Readers preserve forecast order.
function register({ forecast, offer, questionStart, candidates }) {
  const { probe, pin, predictions } = forecast;
  assert.equal(probe, offer.id);
  assert.match(pin, /^[a-f0-9]{64}$/);
  const context = {
    pin,
    probe,
    owner: offer.owner,
    fact: offer.text,
    question: offer.question,
    question_start: questionStart,
    synthesize: true,
  };
  const allowed = [...new Set(candidates.map((c) => c.signal))].sort();
  assert.ok(predictions.length);
  assert.equal(new Set(predictions.map((p) => p.world)).size, predictions.length);
  return encode({
    profile,
    checker,
    context,
    goal: {
      scope: 'closed',
      expected: { before: 'Pause. ', after: '.' },
      tail: 'exact',
      candidates,
      readers: predictions.map(({ world }) => ({ id: world, allowed })),
      claim: null,
    },
    predictions: predictions.map(({ world, observation }) => ({ id: world, signal: observation })),
  });
}

const committed = new Map();
const pins = {};
mkdirSync(output, { recursive: true });
async function run(name, fact, receive) {
  const directory = resolve(output, name);
  mkdirSync(directory, { recursive: true });
  const file = (key) => resolve(directory, key);
  let bytes, pin;
  function checkStorage() {
    const sealed = readFileSync(file('P.json'));
    assert.deepEqual(sealed, bytes);
    assert.equal(digest(sealed), pin);
    assert.equal(readFileSync(file('PPIN'), 'utf8'), pin + '\n');
  }
  const trial = await capture(
    fact,
    () => {
      checkStorage();
      return receive();
    },
    (published) => {
      bytes = register(published);
      if (committed.has(fact)) assert.deepEqual(bytes, committed.get(fact));
      else committed.set(fact, bytes);
      pin = digest(bytes);
      if (approvals) {
        store(resolve(approvals, name + '.publication.json'), encode(publication(published, pin)));
      }
      store(file('P.json'), bytes);
      store(file('PPIN'), pin + '\n');
      checkStorage();
    },
  );
  checkStorage();
  checkTrial(name, trial);
  if (approvals) {
    store(
      resolve(approvals, name + '.receipt.json'),
      encode({ receipt: receipt(trial), trial: sha(trial) }),
    );
  }
  pins[name] = pin;
  store(file('trial.json'), encode(trial));
}

await run('F', 'D F E key.', () => 'Pause. F.');
await run('FF', 'D F F E key.', () => 'Pause. F.');
await run('X', 'D F E key.', () => 'Pause. X.');
await run('D', 'D F E key.', () => 'Pause. D.');
assert.equal(pins.F, pins.X);
assert.equal(pins.F, pins.D);
assert.notEqual(pins.F, pins.FF);
process.stdout.write(encode(pins));
