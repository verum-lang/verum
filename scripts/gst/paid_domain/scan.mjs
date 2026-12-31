// Optional direct scanner control from the GST root, revision 44f38ab3.
// No training, channel calls or candidate binaries. Addresses relative to raw.
import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
const mod = (name) => import(pathToFileURL(resolve(
  process.cwd(), 'packages/engine/src', name + '.ts')).href);
const { parse } = await mod('prose-syntax');
const { eventScene } = await mod('prose-events');
const { replyForm } = await mod('reply-observer');
const pay = () => {};
const question = 'Who ships?';
const text = 'Kira Sol ships. Sol! SOL? Sol. Later? Sol.';
const scene = eventScene({ text, question }, pay);
assert.deepEqual(scene.facts.flatMap((r) => r.words.map((w) => [w.start, w.end])),
  [[0, 4], [5, 8], [9, 14], [16, 19]]);
const head = question + ' ';
function scan(raw, expected) {
  const rows = [...scene.facts, ...parse(head + raw, pay)];
  const result = replyForm({ rows, end: scene.facts.length }, pay);
  const sites = (result?.sites ?? []).map(({ row, start, width }) =>
    [row.words[start].start - head.length, row.words[start + width - 1].end - head.length]);
  assert.deepEqual(sites, expected);
  return result?.form ?? null;
}
const one = scan('Wait. SOL.', [[6, 9]]);
assert.equal(scan('wait. sOl.', [[6, 9]]), one);
assert.equal(scan('Wait.\vSOL.', [[6, 9]]), one);
assert.equal(scan('Wait. SOL. Later? Sol.', [[6, 9]]), one);
assert.equal(scan('Wait. SOL? Sol.', []), null);
assert.equal(scan('Wait. SHIPS.', []), null);
assert.notEqual(scan('Wait. SOL. sol.', [[6, 9], [11, 14]]), one);
assert.notEqual(scan('Wait. SoL sOL.', [[6, 9], [10, 13]]), one);
process.stdout.write(JSON.stringify({ forms: 8, factCopies: 2, singleReplySites: 1 }) + '\n');
