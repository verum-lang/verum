// Run in the GST repository with the paid distinction API and a Node version supporting .ts.
// No CLI candidate, learned output or stored digest is supplied to the channel.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const { acquireEventDistinctions, appendPaidCut } = await import(
  pathToFileURL(resolve(process.cwd(), 'packages/engine/src/event-session.ts')).href
);
const gap = ' ';
const bind = (canonical) => createHash('sha256').update(canonical, 'utf8').digest('hex');
const seal = (tuple) => bind(JSON.stringify(tuple));
const limit = 2_000_000;
const history = [
  { owner: 'first', text: 'A key. Who key? A.' },
  { owner: 'second', text: 'B key. Who key? Pause. B.' },
];
const target = { owner: 'target', text: 'C C key.', question: 'Who key?' };
const never = async () => assert.fail('unexpected channel access during offline replay');
const offline = { bind, publish: never, read: never, record: never };

export async function capture(fact, readSuffix, beforeAck, question = target.question) {
  const offers = [
    { id: 'a', owner: 'probe-a', text: 'D D key.', question: target.question },
    { id: 'b', owner: 'probe-b', text: fact, question },
  ].map((o) => ({ ...o, cost: 1, available: true }));
  const session = { offers, budget: 1, journal: [] };
  // Physical positions in the ASCII fact, independent of predictions and reply.
  const words = (s) =>
    [...s.matchAll(/[A-Za-z]+/g)].map((m) => ({
      signal: JSON.stringify([m[0].toLowerCase()]),
      address: { start: m.index, end: m.index + m[0].length },
    }));
  const excluded = new Set(words(question).map((w) => w.signal));
  const candidates = words(fact).filter((w) => !excluded.has(w.signal));
  const questionStart = fact.length + gap.length;
  const events = [];
  let forecast, entry, observed, suffix;
  const live = await acquireEventDistinctions(
    history,
    target,
    session,
    limit,
    {
      bind,
      async publish(f) {
        assert.deepEqual(events, []);
        forecast = structuredClone(f);
        events.push('publish');
        assert.equal(forecast.probe, offers[1].id);
        assert.equal(forecast.cost, offers[1].cost);
        await beforeAck?.(
          structuredClone({ forecast, offers, offer: offers[1], questionStart, candidates }),
        );
        events.push('ack');
        return forecast.pin;
      },
      async read(offer, ack) {
        assert.deepEqual(events, ['publish', 'ack']);
        assert.equal(ack, forecast.pin);
        assert.deepEqual(offer, offers[1]);
        events.push('read');
        suffix = await readSuffix();
        return suffix;
      },
      async record(receipt) {
        assert.deepEqual(events, ['publish', 'ack', 'read']);
        assert.deepEqual(receipt, { pin: forecast.pin, probe: forecast.probe, reply: suffix });
        entry = structuredClone(receipt);
        observed = seal([entry.pin, entry.probe, entry.reply]);
        events.push('record');
      },
    },
    { synthesize: true },
  );
  assert.equal(live.status, 'complete');
  assert.deepEqual(events, ['publish', 'ack', 'read', 'record']);
  assert.deepEqual(live.journal, [entry]);
  const paid = { ...session, journal: [entry] };
  const replay = await acquireEventDistinctions(history, target, paid, limit, offline, {
    synthesize: true,
    resume: { observed: [observed], locateReplies: true },
  });
  assert.equal(replay.status, 'complete');
  const { rawSites, ...result } = replay.result;
  assert.deepEqual(result, live.result);
  const { measurements, acquisition, semanticAnswer } = result;
  const { active, steps, worlds, remaining, status, decisions } = acquisition;
  assert.deepEqual(acquisition.observed, [observed]);
  assert.equal(acquisition.errorAt, null);
  assert.equal(acquisition.session, forecast.session);
  assert.equal(acquisition.next, null);
  assert.equal(remaining, 0);
  assert.equal(steps.length, 1);
  assert.equal(semanticAnswer, null);
  assert.equal(result.target.answer, null);
  assert.equal(forecast.probe, 'b');
  assert.equal(forecast.cost, 1);
  assert.deepEqual(
    forecast.predictions,
    worlds.map((w) => ({
      world: w.id,
      observation: w.predictions[1],
      decision: w.decision,
    })),
  );
  const origin = { owner: offers[1].owner, text: fact + gap + question + suffix, questionStart };
  const sourcePin = seal([
    'gst.paid-source/1',
    observed,
    origin.owner,
    origin.text,
    origin.questionStart,
    true,
  ]);
  const start = origin.questionStart + question.length;
  const raw = { start, end: origin.text.length };
  assert.equal(origin.text.slice(raw.start, raw.end), suffix);
  const measured = rawSites.map((site) => ({
    address: { start: start + site.start, end: start + site.end },
    signal: JSON.stringify([suffix.slice(site.start, site.end).toLowerCase()]),
  }));
  // Neither a measured refutation nor an unmeasured reply licenses transfer.
  if (status !== 'determined') {
    await assert.rejects(
      appendPaidCut(history, target, paid, limit, bind, {
        observed: [observed],
        origin,
        sourcePin,
        synthesize: true,
      }),
      /Expected one measured decision/,
    );
  }
  return {
    offers,
    events,
    forecast,
    entry,
    observed,
    origin,
    sourcePin,
    candidates,
    raw,
    rawSites,
    measured,
    measurements,
    steps,
    active,
    remaining,
    decisions,
    status,
    semanticAnswer,
  };
}

export function checkTrial(name, row) {
  const predictions = row.forecast.predictions;
  assert.deepEqual(predictions.map((p) => p.observation).sort(), ['["d"]', '["e"]']);
  assert.equal(new Set(predictions.map((p) => p.world)).size, 2);
  const found = row.candidates.filter((w) => w.signal === '["f"]').map((w) => w.address);
  assert.deepEqual(
    found,
    name === 'FF'
      ? [
          { start: 2, end: 3 },
          { start: 4, end: 5 },
        ]
      : [{ start: 2, end: 3 }],
  );
  if (name === 'X') {
    assert.deepEqual(row.measurements, ['unmeasured']);
    assert.deepEqual(row.rawSites, []);
    assert.equal(row.steps[0].status, 'absent');
    assert.deepEqual(
      row.active,
      predictions.map((p) => p.world),
    );
    assert.equal(row.status, 'inseparable');
  } else {
    assert.deepEqual(row.measurements, ['measured']);
    assert.deepEqual(row.rawSites, [{ probe: 'b', start: 7, end: 8 }]);
    if (name === 'D') {
      assert.equal(row.measured[0].signal, '["d"]');
      assert.equal(row.steps[0].status, 'observed');
      assert.deepEqual(
        row.active,
        predictions.filter((p) => p.observation === '["d"]').map((p) => p.world),
      );
      assert.equal(row.status, 'determined');
      return;
    }
    assert.equal(row.measured[0].signal, '["f"]');
    assert.equal(row.steps[0].status, 'refuted');
    assert.deepEqual(row.active, []);
    assert.equal(row.status, 'refuted');
  }
}

if (import.meta.main ?? import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  const options = process.argv.slice(2);
  assert.ok(!options.length || (options.length === 1 && options[0] === '--space-after-question'));
  const question = options.length ? 'Who key? ' : target.question;
  const run = (fact, suffix) => capture(fact, () => suffix, undefined, question);
  const trials = {
    F: await run('D F E key.', 'Pause. F.'),
    X: await run('D F E key.', 'Pause. X.'),
    FF: await run('D F F E key.', 'Pause. F.'),
  };
  assert.deepEqual(trials.F.forecast, trials.X.forecast);
  assert.notEqual(trials.F.observed, trials.X.observed);
  assert.notEqual(trials.F.forecast.pin, trials.FF.forecast.pin);
  for (const [name, row] of Object.entries(trials)) checkTrial(name, row);
  process.stdout.write(
    JSON.stringify({ history, target, budget: 1, synthesize: true, trials }) + '\n',
  );
}
