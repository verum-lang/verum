import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { NodeFilter, parseHTML } from 'linkedom';
import { diagnosticDisclosure, diagnosticFilterControls, diagnosticReport, diagnosticRow, moduleDiagnosticFilters } from '../src/diagnostics.ts';
import { initializeLanguage, setAttribute, setLocale, t } from '../src/i18n.ts';
import { diagnosticRelatedList, type Diagnostic } from '../src/language.ts';

const shell = readFileSync(new URL('../index.html', import.meta.url), 'utf8');
const range = { start: { line: 0, character: 1 }, end: { line: 0, character: 4 } };
const bad: Diagnostic = { range, severity: 1, code: 'E407', message: 'Unexpected <img> [a.b]',
  data: { verum: { notes: ['generic mismatch'], help: ['check arguments'] } },
  relatedInformation: [{ location: { uri: 'file:///root/lib/other.vr', range }, message: 'declared here' }] };
const warning: Diagnostic = { range, severity: 2, code: 0, message: 'Значение не используется' };
const dependency: Diagnostic = { range, severity: 1, code: 'E407', message: 'unexpected argument' };

function fixture() {
  const { document, window } = parseHTML(shell);
  Object.assign(globalThis, { document, NodeFilter, Node: window.Node, Element: window.Element, CustomEvent: window.CustomEvent });
  document.getElementById('app')!.hidden = false;
  document.getElementById('app')!.removeAttribute('inert');
  document.getElementById('diagnostics-panel')!.hidden = false;
  const controls = document.getElementById('diagnostic-filters')!;
  const query = controls.querySelector('input')!, select = controls.querySelector('select')!;
  const reset = controls.querySelector('button')!, status = document.getElementById('diagnostic-status')!;
  const list = document.getElementById('diagnostics-list')!;
  const notices: string[] = [];
  const announcements: string[] = [];
  let writing: Promise<void> | undefined;
  const filters = moduleDiagnosticFilters(controls, status, {
    iconButton(_, label, action) {
      const button = document.createElement('button');
      setAttribute(button, 'aria-label', label);
      button.addEventListener('click', () => { writing = action(); });
      return button;
    },
    notice: message => notices.push(t(message)),
    announce: message => announcements.push(t(message)),
  });
  const copy = document.getElementById('diagnostic-copy-visible') as HTMLButtonElement;
  const navigated: string[] = [];
  function row(diagnostic: Diagnostic, path?: string) {
    const element = document.createElement('div');
    const entry = document.createElement('button');
    entry.append(diagnostic.message);
    entry.addEventListener('click', () => navigated.push(path ?? 'src/main.vr'));
    element.append(entry);
    const owner = path ?? 'src/main.vr';
    const item = diagnosticRow(element, entry, diagnostic, owner, path === undefined, '/root');
    const disclosure = diagnosticDisclosure(item);
    const links = diagnosticRelatedList(document, diagnostic, {
      currentPath: owner, workspaceRoot: '/root', navigate: target => navigated.push(target.uri),
    });
    if (disclosure) element.append(disclosure.context);
    if (links) element.append(links);
    list.append(element);
    return { ...item, disclosure };
  }
  const rows = [row(bad), row(warning), row(dependency, 'lib/dep.vr')];
  let current = true;
  const state = { count: '', editor: [] as Diagnostic[], updates: 0 };
  function show(items = rows) {
    list.replaceChildren(...items.map(item => item.element));
    filters.show(items, '/root', () => current, (count, editor) => { Object.assign(state, { count, editor }); state.updates++; });
  }
  show();
  return { controls, query, reset, status, filters, state, list, rows, row, show, navigated,
    copy, notices, announcements,
    write() { copy.dispatchEvent(new window.Event('click')); return writing; },
    stale() { current = false; },
    visible: () => rows.filter(item => !item.element.hidden).map(item => item.diagnostic),
    search(value: string) { query.value = value; query.dispatchEvent(new window.Event('input')); },
    level(value: number) { select.options[value].selected = true; select.dispatchEvent(new window.Event('change')); },
    key(key: string, isComposing = false, modifiers: Partial<KeyboardEvent> = {}) {
      const event = Object.assign(new window.Event('keydown', { bubbles: true, cancelable: true }), { key, isComposing }, modifiers);
      query.dispatchEvent(event);
      return event.defaultPrevented;
    },
  };
}

test('module and dependency results use literal terms, code, paths and severity in source order', () => {
  const f = fixture();
  assert.equal(f.state.count, '3');
  assert.deepEqual(f.state.editor, [bad, warning]);
  assert.ok(f.reset.disabled);
  f.search(' e407   UnEXPECTED ');
  assert.deepEqual(f.visible(), [bad, dependency]);
  assert.equal(f.state.count, '2/3');
  assert.deepEqual(f.state.editor, [bad]);
  f.search('LIB\\dep.vr');
  assert.deepEqual(f.visible(), [dependency]);
  assert.deepEqual(f.state.editor, []);
  f.level(2);
  assert.equal(f.state.count, '0/3');
  assert.equal(f.status.textContent, 'No matching findings');
  f.search(' ЗНАЧЕНИЕ 0 src/main.vr');
  assert.deepEqual(f.visible(), [warning]);
  assert.deepEqual(f.state.editor, [warning]);
  f.filters.setProjectScope(true);
  assert.ok(f.controls.hidden);
  assert.deepEqual(f.state.editor, [bad, warning]);
  f.filters.setProjectScope(false);
  assert.deepEqual(f.state.editor, [warning]);
  f.reset.click();
  assert.ok(f.reset.disabled);
  assert.deepEqual(f.visible(), [bad, warning, dependency]);
  assert.equal(f.state.count, '3');
});

test('a copied primary location selects one of two E400 findings without reordering or reviving stale actions', async () => {
  const f = fixture();
  const receiver: Diagnostic = {
    code: 'E400', severity: 1, message: 'cannot infer the receiver type for method `message`',
    range: { start: { line: 6, character: 50 }, end: { line: 6, character: 64 } },
    data: { verum: { notes: ['while checking function `direct_catch`'] } },
  };
  const callback: Diagnostic = {
    code: 'E400', severity: 1, message: 'Type mismatch',
    range: { start: { line: 5, character: 63 }, end: { line: 5, character: 98 } },
    data: { verum: { help: ['This position requires a provably synchronous callable'] } },
  };
  const rows = [f.row(receiver), f.row(callback)];
  const selected: Diagnostic[] = [];
  for (const row of rows) row.entry.addEventListener('click', () => selected.push(row.diagnostic));
  f.show(rows);
  f.search('E400');
  assert.deepEqual(f.state.editor, [receiver, callback]);
  f.search('E400 7:51 direct_catch');
  assert.equal(f.state.count, '1/2');
  assert.deepEqual(f.state.editor, [receiver]);
  assert.ok(f.key('Enter'));
  f.search('"src\\main.vr:6:64" E400 synchronous');
  assert.deepEqual(f.state.editor, [callback]);
  assert.ok(f.key('Enter'));
  assert.deepEqual(selected, [receiver, callback]);
  f.search('E400 6:64 direct_catch');
  assert.equal(f.state.count, '0/2');
  assert.equal(f.key('Enter'), false);
  f.search('src/main.vr:6:64');
  f.stale();
  assert.equal(f.key('Enter'), false);
  await f.write();
  assert.deepEqual(selected, [receiver, callback]);
  assert.deepEqual(f.notices, ['Diagnostics changed. Select a current finding.']);
});

test('related paths match their visible spelling without changing the navigation URI', () => {
  const f = fixture();
  const uri = new URL('file:///root/lib/моя схема.vr').href;
  const item: Diagnostic = { ...bad, relatedInformation: [
    { message: 'declared here', location: { uri, range } },
    { message: 'invalid separator', location: { uri: 'file:///root/lib%2Falias.vr', range } },
  ] };
  const row = f.row(item);
  f.show([row, f.rows[1]]);
  const link = row.element.querySelector<HTMLButtonElement>('.diagnostic-related-item')!;
  assert.equal(link.querySelector('.diagnostic-related-loc')!.textContent, 'lib/моя схема.vr:1:2');
  f.search('"lib/МОЯ СХЕМА.vr"');
  assert.equal(f.state.count, '1/2');
  assert.deepEqual(f.state.editor, [item]);
  assert.ok(f.key('Enter'));
  link.click();
  assert.deepEqual(f.navigated, ['src/main.vr', uri]);
  f.search(uri);
  assert.equal(f.state.count, '1/2');
  f.search('lib/alias.vr');
  assert.equal(f.state.count, '0/2');
  assert.equal(f.key('Enter'), false);
});

test('module queries combine literal phrases with unordered terms while typing', () => {
  const f = fixture();
  for (const empty of ['', '  ', '"', '""', ' "   " ']) {
    f.search(empty);
    assert.equal(f.state.count, '3');
    assert.deepEqual(f.state.editor, [bad, warning]);
  }
  f.search('  argument   E407\tunexpected ');
  assert.deepEqual(f.visible(), [bad, dependency]);
  for (const phrase of ['E407 "unexpected arg', '"Unexpected argument"  e407']) {
    f.search(phrase);
    assert.deepEqual(f.visible(), [dependency]);
    assert.deepEqual(f.state.editor, []);
  }
  assert.ok(f.key('Enter'));
  f.search('"GENERIC mismatch"  src\\main.vr  "<img> [a.b]"');
  assert.deepEqual(f.visible(), [bad]);
  assert.deepEqual(f.state.editor, [bad]);
  assert.ok(f.key('Enter', false, { shiftKey: true }));
  for (const miss of ['"argument unexpected"', '"unexpected  argument"', '"E407 unexpected"']) {
    f.search(miss);
    assert.equal(f.state.count, '0/3');
    assert.equal(f.key('Enter'), false);
    assert.ok(f.copy.disabled);
  }
  assert.deepEqual(f.navigated, ['lib/dep.vr', 'src/main.vr']);
});

test('project search, severity and Escape cannot overwrite module filters or restrict project F8', () => {
  const f = fixture();
  f.search('lib/dep.vr');
  f.level(1);
  assert.deepEqual(f.state.editor, []);
  f.filters.setProjectScope(true);
  assert.deepEqual(f.state.editor, [bad, warning]);
  const updates = f.state.updates;
  const window = document.defaultView!;
  const controls = document.getElementById('lint-filters')!;
  controls.hidden = false;
  const project = diagnosticFilterControls(controls, () => {});
  project.query.value = 'absent';
  project.query.dispatchEvent(new window.Event('input'));
  project.severity.options[2].selected = true;
  project.severity.dispatchEvent(new window.Event('change'));
  for (const key of ['F8', 'Escape']) {
    const event = Object.assign(new window.Event('keydown', { bubbles: true, cancelable: true }), { key });
    project.query.dispatchEvent(event);
    assert.equal(event.defaultPrevented, key === 'Escape');
  }
  assert.equal(project.query.value, '');
  assert.equal(project.severity.value, '');
  assert.equal(f.state.updates, updates);
  assert.deepEqual(f.state.editor, [bad, warning]);
  f.filters.setProjectScope(false);
  assert.equal(f.query.value, 'lib/dep.vr');
  assert.equal(f.controls.querySelector('select')!.value, '1');
  assert.deepEqual(f.visible(), [dependency]);
  assert.deepEqual(f.state.editor, []);
});

test('search and copy use collapsed evidence without building any hidden messages', () => {
  const f = fixture();
  assert.equal(f.rows[1].disclosure, null);
  const issues = Array.from({ length: 200 }, (_, index) => f.row({
    ...bad, data: { verum: { notes: ['expected Text'], help: ['use field ' + index] } },
  }));
  f.show(issues);
  f.search('"use field 129" expected');
  assert.equal(f.state.count, '1/200');
  assert.deepEqual(f.state.editor, [issues[129].diagnostic]);
  assert.match(diagnosticReport(issues[129], '/root'), /use field 129/);
  assert.equal(f.list.querySelectorAll('dl[hidden]').length, 200);
  assert.equal(f.list.querySelectorAll('dl *').length, 0);
  assert.equal(issues[129].disclosure!.toggle(), true);
  assert.equal(f.list.querySelectorAll('dd').length, 2);
});

test('a disclosure creates a local edit once and updates only labels when the language changes', () => {
  const f = fixture();
  const fix = { message: 'Try <b>x</b>', replacement: 'x', range };
  const issue = { ...bad, data: { verum: { notes: ['Context'], suggestedFixes: [fix, { ...fix, uri: 'other.vr' }] } } };
  const row = diagnosticRow(f.rows[0].element, f.rows[0].entry, issue, 'main.vr', true);
  let created = 0;
  const disclosure = diagnosticDisclosure(row, edit => {
    assert.equal(edit, fix);
    created++;
    const button = document.createElement('button');
    button.textContent = edit.message;
    return button;
  })!;
  const { context } = disclosure;
  row.element.append(context);
  assert.equal(created, 0);
  assert.ok(context.hidden);
  try {
    setLocale('ru');
    assert.equal(disclosure.toggle(), true);
    assert.equal(created, 1);
    assert.equal(context.querySelector('dt')!.textContent, 'Контекст');
    assert.equal(context.querySelector('dd')!.textContent, 'Context');
    assert.equal(context.querySelector('b'), null);
    const button = context.querySelector('button')!;
    assert.equal(button.textContent, fix.message);
    assert.equal(disclosure.toggle(), false);
    assert.ok(context.hidden);
    setLocale('en');
    assert.equal(disclosure.toggle(), true);
    assert.equal(context.querySelector('dt')!.textContent, 'Context');
    assert.equal(context.querySelector('button'), button);
    assert.equal(created, 1);
  } finally {
    setLocale('en');
  }
});

test('filtering keeps expanded notes and related navigation with their parent and never parses markup', () => {
  const f = fixture();
  f.rows[0].disclosure!.toggle();
  const details = f.list.querySelector('dl')!;
  const link = f.list.querySelector<HTMLButtonElement>('.diagnostic-related-item')!;
  f.search('.*');
  assert.deepEqual(f.visible(), []);
  assert.equal(link.closest('[hidden]'), f.rows[0].element);
  f.search('<img> [a.b] generic declared');
  assert.deepEqual(f.visible(), [bad]);
  assert.equal(f.list.querySelector('img'), null);
  assert.equal(f.list.querySelector('dl'), details);
  assert.equal(f.rows[0].element.hidden, false);
  assert.equal(details.hidden, false);
  assert.equal(f.list.querySelector<HTMLButtonElement>('.diagnostic-related-item'), link);
  link.click();
  assert.deepEqual(f.navigated, ['file:///root/lib/other.vr']);
});

test('Escape clears active filters only and does not intercept F8 or composition', () => {
  const f = fixture();
  assert.equal(f.key('Escape'), false);
  f.search('absent');
  f.level(3);
  assert.equal(f.key('F8'), false);
  assert.equal(f.key('Escape', true), false);
  assert.equal(f.state.count, '0/3');
  assert.equal(f.key('Escape'), true);
  assert.equal(f.query.value, '');
  assert.equal(f.state.count, '3');
  assert.equal(f.key('Escape'), false);
});

test('stale or invalidated snapshots cannot republish old ranges or replace pending analysis', () => {
  const f = fixture();
  f.stale();
  f.search('E407');
  assert.equal(f.state.updates, 1);
  assert.deepEqual(f.visible(), [bad, warning, dependency]);
  f.filters.invalidate();
  f.list.textContent = 'Waiting…';
  f.level(2);
  assert.ok(f.status.hidden);
  assert.equal(f.list.textContent, 'Waiting…');
  assert.equal(f.state.updates, 1);
  f.filters.invalidate(true);
  assert.equal(f.query.value, '');
  assert.ok(f.reset.disabled);
});

test('reanalysis retains filters and distinguishes no matches from no diagnostics in both languages', () => {
  const f = fixture();
  initializeLanguage();
  setLocale('en');
  f.show([f.row({ range, message: 'info' })]);
  assert.equal(f.status.textContent, '1 diagnostic');
  f.level(4);
  f.filters.invalidate();
  f.show([f.row({ range, message: 'info' }), f.row({ range, severity: 4, message: 'hint' })]);
  assert.equal(f.state.count, '1/2');
  assert.equal(f.state.editor[0].message, 'hint');
  assert.equal(f.status.textContent, '1 of 2 diagnostics');
  f.level(3);
  assert.equal(f.state.editor[0].message, 'info');
  f.search('absent');
  assert.equal(f.status.textContent, 'No matching findings');
  assert.match(f.query.title, /double quotes/);
  setLocale('ru');
  assert.equal(f.status.textContent, 'Совпадений нет');
  assert.match(f.query.title, /двойные кавычки/);
  assert.equal(f.query.getAttribute('aria-description'), f.query.title);
  assert.equal(f.query.placeholder, 'Код, сообщение или путь');
  assert.equal(f.reset.textContent, 'Сбросить фильтры');
  f.show([]);
  assert.equal(f.state.count, '0');
  assert.deepEqual(f.state.editor, []);
  setLocale('en');
  assert.equal(f.status.textContent, 'No module diagnostics');
});

test('copy visible diagnostics as one ordered report scoped to the current revision', async () => {
  const ui = fixture();
  const saved = Object.getOwnPropertyDescriptor(globalThis, 'navigator');
  const writes: string[] = [];
  const clipboard = { async writeText(text: string) { writes.push(text); } };
  Object.defineProperty(globalThis, 'navigator', { configurable: true, value: { clipboard } });
  try {
    setLocale('en');
    ui.level(1);
    assert.equal(ui.copy.disabled, false);
    await ui.write();
    assert.equal(writes.length, 1);
    const report = writes[0];
    assert.ok(report.startsWith('Error E407 · src/main.vr:1:2\nUnexpected <img>'));
    assert.ok(report.includes('generic mismatch') && report.includes('check arguments'));
    assert.ok(report.includes('lib/other.vr:1:2'));
    assert.ok(report.endsWith('Error E407 · lib/dep.vr:1:2\nunexpected argument'));
    assert.doesNotMatch(report, /Значение|file:|\/root|hidden editor/);
    assert.deepEqual(ui.announcements, ['Diagnostics copied (2)']);
    ui.search('E407 "unexpected argument"');
    setLocale('ru');
    assert.equal(ui.copy.getAttribute('aria-label'), 'Скопировать видимые сообщения');
    await ui.write();
    assert.equal(writes[1], 'Ошибка E407 · lib/dep.vr:1:2\nunexpected argument');
    assert.equal(ui.announcements[1], 'Скопировано сообщений (1)');
    ui.search('absent');
    assert.equal(ui.copy.disabled, true);
    await ui.write();
    ui.search('');
    ui.filters.setProjectScope(true);
    assert.equal(ui.copy.disabled, true);
    await ui.write();
    ui.filters.setProjectScope(false);
    assert.equal(ui.copy.disabled, false);
    ui.stale();
    await ui.write();
    ui.filters.invalidate();
    assert.equal(ui.copy.disabled, true);
    await ui.write();
    assert.equal(writes.length, 2);
    assert.equal(ui.announcements.length, 2);
  } finally {
    if (saved) Object.defineProperty(globalThis, 'navigator', saved);
    else Reflect.deleteProperty(globalThis, 'navigator');
    setLocale('en');
  }
});

test('Enter and Shift+Enter follow the displayed primary actions in filtered order', () => {
  const f = fixture();
  const enter = (keys: Partial<KeyboardEvent> = {}) => f.key('Enter', false, keys);
  assert.equal(f.query.getAttribute('aria-keyshortcuts'), 'Enter Shift+Enter');
  f.search('E407');
  assert.ok(enter());
  assert.ok(enter({ shiftKey: true }));
  assert.deepEqual(f.navigated, ['src/main.vr', 'lib/dep.vr']);
  for (const key of ['metaKey', 'ctrlKey', 'altKey', 'repeat', 'isComposing']) {
    assert.equal(enter({ [key]: true }), false, key);
  }
  f.search('no match');
  assert.equal(enter(), false);
  f.search('lib/dep.vr');
  f.filters.setProjectScope(true);
  assert.equal(enter(), false);
  f.filters.setProjectScope(false);
  assert.ok(enter());
  f.stale();
  assert.equal(enter(), false);
  f.filters.invalidate();
  assert.equal(enter(), false);
  assert.deepEqual(f.navigated, ['src/main.vr', 'lib/dep.vr', 'lib/dep.vr']);
});

test('filter navigation skips disabled, detached and inert actions without falling through to other rows', () => {
  const f = fixture();
  f.rows[0].entry.disabled = true;
  assert.equal(f.key('Enter'), false);
  f.rows[0].entry.disabled = false;
  f.list.setAttribute('inert', '');
  assert.equal(f.key('Enter'), false);
  f.list.removeAttribute('inert');
  f.rows[0].entry.remove();
  assert.equal(f.key('Enter'), false);
  assert.deepEqual(f.navigated, []);
});
