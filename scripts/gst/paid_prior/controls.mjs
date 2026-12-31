// Run from GST, with this module next to the approved bundle.
// The negative copies have no Verum executable, so a late refusal cannot pass.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { cpSync, existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { sha } from './trial.mjs';

const [inputs, out] = process.argv.slice(2);
const bundle = dirname(fileURLToPath(import.meta.url));
mkdirSync(out);
for (const item of ['approved', 'prior.json', 'trial.mjs', 'review.mjs']) {
  cpSync(resolve(bundle, item), resolve(out, item), { recursive: true });
}
assert(!existsSync(resolve(out, 'paid-replay')));
const checks = [];
const zeros = '0'.repeat(64);
function selected(t) {
  return t.offers.find((o) => o.id === t.forecast.probe);
}
function check(name, reason, mutate, label = 'F') {
  const dir = resolve(out, name);
  const submitted = resolve(dir, 'input');
  const generated = resolve(dir, 'requests');
  mkdirSync(dir);
  for (const key of ['D', 'F', 'FF', 'X']) {
    cpSync(resolve(inputs, key), resolve(submitted, key), { recursive: true });
  }
  const file = resolve(submitted, label, 'trial.json');
  const t = JSON.parse(readFileSync(file));
  mutate(t);
  writeFileSync(file, JSON.stringify(t) + '\n');
  const r = spawnSync(process.execPath, [resolve(out, 'review.mjs'), submitted, generated], {
    encoding: 'utf8',
    timeout: 10000,
  });
  assert.equal(r.status, 2, name + ' ' + r.stderr);
  assert.equal(r.stdout, '', name);
  assert.deepEqual(
    JSON.parse(r.stderr),
    { outcome: 'unknown', phase: 'capture', case: label, reason },
    name,
  );
  assert(!existsSync(generated), name);
  checks.push({ name, case: label, reason, exit: r.status });
}
check('entry-pin', 'entry_pin', (t) => (t.entry.pin = zeros));
check('entry-probe', 'entry_probe', (t) => (t.entry.probe = 'a'));
check('entry-reply', 'origin_text', (t) => (t.entry.reply = 'Pause. D.'));
check('forecast-pin', 'forecast_pin', (t) => (t.forecast.pin = zeros));
check('forecast-probe', 'forecast_probe', (t) => (t.forecast.probe = 'a'));
check('forecast-session', 'publication_mismatch', (t) => (t.forecast.session = zeros));
check(
  'forecast-decision',
  'publication_mismatch',
  (t) => (t.forecast.predictions[1].decision = '[]'),
);
check(
  'forecast-prediction',
  'publication_mismatch',
  (t) => (t.forecast.predictions[0].observation = '["f"]'),
);
check('offer-id', 'offer_selection', (t) => (selected(t).id = 'different'));
check('offer-duplicate', 'offer_selection', (t) => t.offers.push(selected(t)));
check('offer-owner', 'offer_owner', (t) => (selected(t).owner = 'probe-a'));
check('offer-fact', 'offer_text', (t) => (selected(t).text = 'D E F key.'));
check('offer-question', 'offer_question', (t) => (selected(t).question += ' '));
check('offer-cost', 'offer_cost', (t) => selected(t).cost++);
check('offer-available', 'offer_unavailable', (t) => (selected(t).available = false));
check('offer-reordered', 'offer_list_mismatch', (t) => t.offers.reverse());
check('offer-and-forecast-cost', 'selected_offer_mismatch', (t) => {
  selected(t).cost++;
  t.forecast.cost++;
});
check('origin-owner', 'origin_owner', (t) => (t.origin.owner = 'probe-a'));
check('origin-index', 'origin_question_start', (t) => t.origin.questionStart++);
check('receipt', 'observed_mismatch', (t) => (t.observed = zeros));
check('source-pin', 'source_pin_mismatch', (t) => (t.sourcePin = zeros));
check('missing-ack', 'event_order', (t) => t.events.splice(1, 1));
check('reversed-sites', 'candidate_mismatch', (t) => t.candidates.reverse(), 'FF');
check('alter-final', 'entry_pin', (t) => (t.entry.pin = zeros), 'D');
check('replace-response-with-matching-digests', 'receipt_mismatch', (t) => {
  t.entry.reply = 'Pause. D.';
  t.origin.text = t.origin.text.replace('Pause. F.', 'Pause. D.');
  t.observed = sha([t.entry.pin, t.entry.probe, t.entry.reply]);
  t.sourcePin = sha([
    'gst.paid-source/1',
    t.observed,
    t.origin.owner,
    t.origin.text,
    t.origin.questionStart,
    true,
  ]);
});
check('computed-status', 'trial_mismatch', (t) => (t.status = 'determined'));
check('oversize', 'resource_exhausted', (t) => (t.entry.reply = ' '.repeat(1024 * 1024)));
check('entry-and-publication', 'forecast_pin', (t) => {
  t.entry.pin = t.forecast.pin = zeros;
});
process.stdout.write(JSON.stringify(checks) + '\n');
