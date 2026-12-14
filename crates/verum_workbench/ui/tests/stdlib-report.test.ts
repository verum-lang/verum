import test from 'node:test';
import assert from 'node:assert/strict';
import { NodeFilter, parseHTML } from 'linkedom';
import { setLocale } from '../src/i18n.ts';
import { parseStdlibReport, stdlibReportSection } from '../src/stdlib-report.ts';

const { document, Node, Event, Element, CustomEvent } = parseHTML('<html><body></body></html>');
Object.assign(globalThis, { document, Node, NodeFilter, Element, CustomEvent });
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

function filters(section: HTMLElement) {
  const search = section.querySelector<HTMLInputElement>('input[type=search]')!;
  const clear = section.querySelector('button')!;
  const count = section.querySelector('#' + search.getAttribute('aria-describedby'))!;
  const apply = (query: string) => {
    search.value = query;
    search.dispatchEvent(new Event('input'));
  };
  const owners = () => [...section.querySelectorAll('details:not([hidden]) summary')].map(node => node.textContent);
  const offsets = () => [...section.querySelectorAll('details:not([hidden]) p:not([hidden]) span')].map(node => node.textContent);
  return { search, clear, count, apply, owners, offsets };
}

test('filter module, function and literal operation names without changing build totals or counting hidden sites', async () => {
  const { section, select, status } = view();
  const extra = { ...op, function: 'normalize', operation: '@apply("x.y")', offset: 81 };
  await select(new File([JSON.stringify({ affected_modules: 2, operations: [op, other, { ...op, offset: 77 }, extra] })], 'log.json'));
  const { search, clear, count, apply, owners, offsets } = filters(section);
  assert.equal(section.querySelector('label[for="' + search.id + '"]')!.textContent, 'Filter by module, function or operation');
  assert.equal(count.getAttribute('role'), 'status');
  assert.equal(count.textContent, 'Showing 4 of 4.');
  assert.ok(clear.disabled);
  const [first, second] = section.querySelectorAll('details');
  first.open = false;
  second.open = true;
  apply('  MATH.CuB  ');
  assert.deepEqual(owners(), [op.module + ' (3)']);
  assert.equal(count.textContent, 'Showing 3 of 4.');
  assert.ok(first.open);
  apply('NORMALIZE');
  assert.deepEqual(owners(), [op.module + ' (1)']);
  assert.deepEqual(offsets(), ['Byte offset 81']);
  apply('@BUILTIN_');
  assert.deepEqual(offsets(), ['Byte offset 40', 'Byte offset 77']);
  assert.equal(count.textContent, 'Showing 2 of 4.');
  apply('x.y');
  assert.deepEqual(offsets(), ['Byte offset 81']);
  apply('   ');
  assert.equal(offsets().length, 4);
  apply('.*');
  assert.deepEqual(owners(), []);
  assert.equal(count.textContent, 'No matching operations (0 of 4).');
  assert.equal(status.textContent, 'Affected modules: 2. Unavailable operations: 4.');
  assert.equal(clear.disabled, false);
  clear.click();
  assert.equal(search.value, '');
  assert.equal(count.textContent, 'Showing 4 of 4.');
  assert.deepEqual(owners(), [op.module + ' (3)', other.module + ' (1)']);
  assert.equal(offsets().length, 4);
  assert.equal(first.open, false);
  assert.equal(second.open, true);
  assert.ok(clear.disabled);
});

test('switching languages updates the live filter without translating the evidence or losing the query', async () => {
  const { section, select, status } = view();
  document.body.append(section);
  try {
    await select(new File([line], 'build.log'));
    const { search, clear, count, apply, owners, offsets } = filters(section);
    apply('MeMory');
    setLocale('ru');
    assert.equal(search.value, 'MeMory');
    assert.equal(section.querySelector('label[for="' + search.id + '"]')!.textContent, 'Поиск по модулю, функции или операции');
    assert.equal(clear.textContent, 'Сбросить фильтр');
    assert.equal(count.textContent, 'Показано 1 из 3.');
    assert.equal(status.textContent, 'Затронуто модулей: 2. Недоступных операций: 3.');
    assert.deepEqual(owners(), [other.module + ' (1)']);
    assert.deepEqual(offsets(), ['Смещение в байтах 0']);
    apply('does not exist');
    assert.equal(count.textContent, 'Совпадений нет (0 из 3).');
    setLocale('en');
    assert.equal(count.textContent, 'No matching operations (0 of 3).');
  } finally {
    section.remove();
    setLocale('en');
  }
});

test('loading, replacing or rejecting a report drops the old query and results', async () => {
  const { section, select, status } = view();
  const valid = new File([line], 'log');
  const fresh = new File([JSON.stringify({ affected_modules: 1, operations: [other] })], 'fresh.json');
  const absent = () => assert.equal(section.querySelector('input[type=search], button, #stdlib-report-matches, details'), null);
  absent();
  await select(valid);
  filters(section).apply('cubical');
  let finish!: (bytes: ArrayBuffer) => void;
  await select({ size: valid.size, arrayBuffer: () => new Promise(resolve => { finish = resolve; }) });
  assert.match(status.textContent!, /Reading/);
  absent();
  await select(fresh);
  const { search, apply, count, owners } = filters(section);
  assert.equal(search.value, '');
  assert.deepEqual(owners(), [other.module + ' (1)']);
  assert.equal(count.textContent, 'Showing 1 of 1.');
  apply('missing');
  finish(await valid.arrayBuffer());
  await new Promise(resolve => setImmediate(resolve));
  assert.equal(filters(section).count.textContent, 'No matching operations (0 of 1).');
  await select(new File(['{'], 'bad.json'));
  assert.match(status.textContent!, /Invalid/);
  absent();
  await select(valid);
  assert.equal(filters(section).search.value, '');
  await select(new File([empty], 'zero.json'));
  absent();
  await select();
  absent();
});

function pair() {
  const active = view();
  const previous = active.section.querySelector<HTMLInputElement>('#stdlib-report-previous')!;
  const status = active.section.querySelector('#' + previous.getAttribute('aria-describedby'))!;
  const changes = active.section.querySelector<HTMLElement>('#stdlib-report-comparison')!;
  const compare = (file?: Partial<File>) => {
    Object.defineProperty(previous, 'files', { configurable: true, value: file ? [file] : [] });
    previous.dispatchEvent(new Event('change'));
    return new Promise(resolve => setImmediate(resolve));
  };
  const clear = () => active.section.querySelector<HTMLButtonElement>('#stdlib-report-previous + button');
  const captions = () => [...changes.querySelectorAll('summary, div')].map(item => item.textContent);
  const absent = () => { assert.ok(changes.hidden); assert.equal(changes.textContent, ''); };
  return { ...active, previous, previousStatus: status, changes, compare, clear, captions, absent };
}

function reportFile(...operations: (typeof op)[]) {
  return new File([JSON.stringify({ operations, affected_modules: new Set(operations.map(row => row.module)).size })], 'report.json');
}

test('comparison matches repeated calls as a multiset and leaves the current filter independent', async () => {
  const { section, select, compare, previous, previousStatus, changes, captions, absent } = pair();
  assert.equal(section.querySelector('label[for="' + previous.id + '"]')!.textContent, 'Previous report (optional)');
  assert.equal(previousStatus.getAttribute('role'), 'status');
  assert.ok(section.querySelector('#' + changes.getAttribute('aria-labelledby')));
  await select(reportFile({ ...op, offset: 99 }, other, { ...other, offset: 21 }, { ...other, offset: 88 },
    { ...op, module: 'core.test' }));
  const { search, apply, count } = filters(section);
  apply('core.test');
  absent();
  await compare(reportFile(op, { ...op, offset: 80 }, { ...op, offset: 90 }, { ...other, offset: 44 }));
  assert.equal(changes.hidden, false);
  assert.match(changes.textContent!, /Affected modules: 2 → 3. Reported sites: 4 → 5/);
  assert.deepEqual(captions(), ['Added · Sites: 3 · Modules: 2', 'No longer listed · Sites: 2 · Modules: 1',
    'Still listed · Sites: 2 · Modules: 2']);
  const [added, removed, remaining] = changes.querySelectorAll('details');
  assert.deepEqual([...added.querySelectorAll('span')].map(s => s.textContent), ['×2', '×1']);
  assert.deepEqual([...removed.querySelectorAll('code')].map(e => e.textContent), [op.module, op.function, op.operation]);
  assert.equal(removed.querySelector('span')!.textContent, '×2');
  assert.equal(remaining.querySelectorAll('span').length, 2);
  assert.equal(search.value, 'core.test');
  assert.equal(count.textContent, 'Showing 1 of 5.');
  assert.match(changes.textContent!, /cannot establish language readiness/);
});

test('reordered calls and shifted offsets stay matched, while changes of owner, function or operation remain visible', async () => {
  const { select, compare, captions, changes } = pair();
  await compare(new File([line], 'previous.log'));
  await select(reportFile({ ...other, offset: 7 }, { ...op, offset: 100 }, { ...op, offset: 101 }));
  assert.deepEqual(captions(), ['Added · Sites: 0 · Modules: 0', 'No longer listed · Sites: 0 · Modules: 0',
    'Still listed · Sites: 3 · Modules: 2']);
  assert.equal(changes.querySelectorAll('details').length, 1);
  const old = { ...op, module: 'a:b', function: 'c' };
  await compare(reportFile(old));
  for (const change of [{ module: 'a', function: 'b:c' }, { function: 'C' }, { operation: '@changed' }]) {
    await select(reportFile({ ...old, ...change }));
    assert.deepEqual(captions(), ['Added · Sites: 1 · Modules: 1', 'No longer listed · Sites: 1 · Modules: 1',
      'Still listed · Sites: 0 · Modules: 0']);
  }
});

test('empty reports compare in either direction, absent or malformed reports never stand for zero', async () => {
  const { select, compare, absent, previousStatus, changes, captions, section } = pair();
  await compare(reportFile(op));
  absent();
  await select(reportFile());
  assert.equal(captions()[1], 'No longer listed · Sites: 1 · Modules: 1');
  assert.equal(section.querySelector('#stdlib-report-filter'), null);
  await compare(reportFile());
  assert.equal(changes.hidden, false);
  assert.equal(changes.querySelector('details'), null);
  assert.equal(captions().length, 3);
  await select(reportFile(op));
  assert.equal(captions()[0], 'Added · Sites: 1 · Modules: 1');
  const { search, apply } = filters(section);
  apply('unglue');
  for (const file of [new File(['complete'], 'unknown'), new File([line + '\n' + line], 'two.log'),
    new File([raw.replace('":2,', '":1,')], 'wrong.json'), new File([new Uint8Array([255])], 'bad.log'),
    { size: 10, arrayBuffer: async () => { throw Error('untrusted path'); } }, { size: 33 * 1024 * 1024 }]) {
    await compare(reportFile(op));
    assert.equal(changes.hidden, false);
    await compare(file);
    absent();
    assert.equal(search.value, 'unglue');
    assert.doesNotMatch(previousStatus.textContent!, /untrusted path|listed no unavailable/);
  }
  await compare(reportFile(op));
  await select(new File(['{'], 'broken.json'));
  absent();
  await select(reportFile(op));
  assert.equal(captions()[2], 'Still listed · Sites: 1 · Modules: 1');
  await select();
  absent();
});

test('clearing the optional file cancels its pending read and restores focus, and each picker publishes only its newest result', async () => {
  const { select, compare, changes, clear, previous, absent, captions } = pair();
  const file = reportFile(op);
  let resolve!: (bytes: ArrayBuffer) => void;
  const slow = { size: file.size, arrayBuffer: () => new Promise<ArrayBuffer>(done => { resolve = done; }) };
  await select(file);
  await compare(file);
  await compare(slow);
  absent();
  let focused = false;
  previous.focus = () => { focused = true; };
  clear()!.click();
  assert.equal(focused, true);
  assert.equal(clear(), null);
  resolve(await file.arrayBuffer());
  await new Promise(done => setImmediate(done));
  absent();
  await compare(slow);
  await compare(reportFile());
  resolve(await file.arrayBuffer());
  await new Promise(done => setImmediate(done));
  assert.equal(captions()[0], 'Added · Sites: 1 · Modules: 1');
  await select(slow);
  absent();
  await compare(file);
  absent();
  await select(reportFile());
  resolve(await file.arrayBuffer());
  await new Promise(done => setImmediate(done));
  assert.equal(captions()[1], 'No longer listed · Sites: 1 · Modules: 1');
  clear()!.click();
  assert.ok(changes.hidden);
  absent();
});

test('comparison localizes live, treats evidence as text and bounds the previous file independently', async () => {
  const { section, select, compare, changes, previousStatus, clear, captions, absent } = pair();
  document.body.append(section);
  try {
    await select(reportFile());
    const external = { ...op, function: '<img src="private">{count}' };
    const many = Array.from({ length: 4096 }, (_, offset) => ({ ...external, offset }));
    await compare(reportFile(...many));
    assert.equal(changes.querySelector('img'), null);
    assert.equal(changes.querySelectorAll('details p').length, 1);
    assert.equal(changes.querySelector('span')!.textContent, '×4,096');
    const details = changes.querySelector('details')!;
    details.open = true;
    setLocale('ru');
    assert.equal(details.open, true);
    assert.equal(captions()[1], 'Исчезли из отчёта · Мест: ' + (4096).toLocaleString('ru') + ' · Модулей: 1');
    assert.equal(clear()!.textContent, 'Убрать предыдущий отчёт');
    assert.equal(changes.querySelectorAll('code')[1].textContent, external.function);
    assert.match(changes.textContent!, /готовности языка/);
    await compare(reportFile(...many, { ...external, offset: 4096 }));
    assert.match(previousStatus.textContent!, /32 МиБ/);
    absent();
  } finally {
    section.remove();
    setLocale('en');
  }
});
