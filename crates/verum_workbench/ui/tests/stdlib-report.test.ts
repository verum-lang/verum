import test from 'node:test';
import assert from 'node:assert/strict';
import { parseHTML } from 'linkedom';
import { parseStdlibReport, stdlibReportSection } from '../src/stdlib-report.ts';

const { document, Node, Event } = parseHTML('<html><body></body></html>');
Object.assign(globalThis, { document, Node });
const op = { module: 'core.math.cubical', function: 'unglue', offset: 40, operation: '@builtin_unglue' };
const other = { module: 'core.intrinsics.memory', function: 'transmute', offset: 0, operation: '@intrinsic("transmute")' };
const raw = JSON.stringify({ affected_modules: 2, operations: [op, other, { ...op, offset: 77 }] });
const line = '[stdlib-unavailable] ' + raw;
const empty = '{"affected_modules":0,"operations":[]}';

test('JSON and the producer log retain lexical owners, offsets and distinct call sites', () => {
  for (const input of [raw, line, 'earlier output\r\n' + line + '\r\nlater output']) {
    const report = parseStdlibReport(input);
    if (typeof report === 'string') assert.fail(report);
    assert.equal(report.count, 3);
    assert.deepEqual([...report.rows], [[op.module, [op, { ...op, offset: 77 }]], [other.module, [other]]]);
  }
  assert.deepEqual(parseStdlibReport(empty), { rows: new Map(), count: 0 });
  assert.equal(parseStdlibReport('build succeeded'), 'missing');
  assert.equal(parseStdlibReport(line + '\n[stdlib-unavailable] ' + empty), 'multiple');
  assert.equal(parseStdlibReport(line + '\n[stdlib-unavailable] {'), 'multiple');
  assert.equal(parseStdlibReport(raw.replace('":2,', '":1,')), 'mismatch');
});

test('corruption, repeated fields and contradictory or duplicate rows fail closed', () => {
  for (const input of [
    '[stdlib-unavailable]', line.slice(0, -1), line + ' trailing', '[stdlib-unavailable] null',
    '{"affected_modules":"0","operations":[]}', '{"affected_modules":0,"operations":null}',
    '{"affected_modules":0}', '{"affected_modules":0,"operations":[],"extra":false}',
    '{"affected_modules":6,"affected_modules":0,"operations":[]}',
    String.raw`{"operati\u006fns":[1],"operations":[],"affected_modules":0}`,
    raw.replace('"offset":0', '"offset":100,"offset":0'),
    JSON.stringify({ affected_modules: 1, operations: [op, op] }),
    JSON.stringify({ affected_modules: 1, operations: [op, { ...op, operation: '@other' }] }),
    ...[null, -1, 4294967296, 1.5, '1'].map(offset =>
      JSON.stringify({ affected_modules: 1, operations: [{ ...op, offset }] })),
    ...[{ module: ' ' }, { function: '\n' }, { operation: '' }, { operation: 'unrecognized' }].map(bad =>
      JSON.stringify({ affected_modules: 1, operations: [{ ...op, ...bad }] })),
  ]) assert.equal(parseStdlibReport(input), 'invalid', input);
  const excessive = JSON.stringify({ affected_modules: 1,
    operations: Array.from({ length: 4097 }, (_, offset) => ({ ...op, offset })) });
  assert.equal(parseStdlibReport(excessive), 'oversize');
});

function view() {
  const section = stdlibReportSection();
  const input = section.querySelector('input')!, status = section.querySelector('[role=status]')!;
  const select = (file?: Partial<File>) => {
    Object.defineProperty(input, 'files', { configurable: true, value: file ? [file] : [] });
    input.dispatchEvent(new Event('change'));
    return new Promise(resolve => setImmediate(resolve));
  };
  return { section, input, status, select };
}

test('the labelled local picker reports read errors and clears stale operations without interpreting input as markup', async () => {
  const { section, input, status, select } = view();
  assert.equal(section.querySelector('label')!.getAttribute('for'), input.id);
  assert.ok(section.querySelector('#' + input.getAttribute('aria-describedby')));
  assert.equal(status.getAttribute('aria-atomic'), 'true');
  assert.match(status.textContent!, /No report selected/);
  await select(new File([line.replace('unglue', '<b>quote: here</b>')], 'build.log'));
  assert.equal(section.querySelectorAll('details > summary').length, 2);
  assert.match(status.textContent!, /Affected modules: 2. Unavailable operations: 3/);
  assert.match(section.textContent!, /<b>quote: /);
  assert.equal(section.querySelector('b'), null);
  await select({ size: 10, arrayBuffer: async () => { throw Error('private path'); } });
  assert.match(status.textContent!, /Could not read/);
  assert.equal(section.querySelector('details'), null);
  assert.doesNotMatch(status.textContent!, /private path/);
  await select({ size: 10, arrayBuffer: async () => new ArrayBuffer(2) });
  assert.match(status.textContent!, /Could not read/);
  await select({ size: 33 * 1024 * 1024 });
  assert.match(status.textContent!, /32 MiB/);
  await select(new File([new Uint8Array([255])], 'invalid.log'));
  assert.match(status.textContent!, /Invalid/);
  await select(new File(['complete'], 'empty.log'));
  assert.match(status.textContent!, /unknown/);
  await select(new File([empty], 'zero.json'));
  assert.match(status.textContent!, /listed no unavailable operations/);
  await select();
  assert.match(status.textContent!, /No report selected/);
});

test('a slow prior read cannot replace a newer report', async () => {
  const { select, status } = view();
  let finish!: (bytes: ArrayBuffer) => void;
  const stale = new File([empty], 'zero.json');
  await select({ size: stale.size, arrayBuffer: () => new Promise(resolve => { finish = resolve; }) });
  await select(new File([raw], 'report.json'));
  finish(await stale.arrayBuffer());
  await new Promise(resolve => setImmediate(resolve));
  assert.match(status.textContent!, /Affected modules: 2/);
});
