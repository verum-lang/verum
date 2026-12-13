import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import { NodeFilter, parseHTML } from 'linkedom';
import { formatMessage, initializeLanguage, setAttribute, setLocale, t } from '../src/i18n.ts';
import { diagnosticFilterControls, visibleDiagnosticActions } from '../src/diagnostics.ts';
import { lintCoverage, lintPage, lintReports, lintRow, type LintFinding, type LintReport } from '../src/lint.ts';
import { editFileText } from '../src/source.ts';

test('one editor transaction preserves untouched mixed endings and UTF-16 positions', () => {
  const original = '😀a\r\nb\rc\nd';
  assert.equal(editFileText(original, [
    { from: 2, to: 3, insert: 'A' }, { from: 6, to: 7, insert: 'C\nX' },
  ]), '😀A\r\nb\rC\r\nX\nd');
  assert.equal(editFileText(original, [{ from: 3, to: 4, insert: '' }]), '😀ab\rc\nd');
});

test('project lint filters across files and preserves partial parser coverage under pagination', () => {
  const finding = { rule: 'unused-import', severity: 2, message: 'Unused mount', position: null, edits: [] };
  const report: LintReport = { schema_version: 1, files: [
    { path: 'pkg/a.vr', source_hash: 'a', parsed: false, findings: [] },
    { path: 'pkg/b.vr', source_hash: 'b', parsed: true, findings: [finding, finding] },
    { path: 'clean.vr', source_hash: 'c', parsed: true, findings: [] },
  ] };
  const first = lintPage(report, '', 1);
  assert.deepEqual([first.total, first.parsed, first.matched, first.shown], [3, 2, 3, 1]);
  assert.deepEqual(first.groups.map(group => group.findings), [[null]]);
  const selection = lintPage(report, 'B.VR mount', 1);
  assert.deepEqual([selection.matched, selection.shown, selection.count], [2, 1, '2/3']);
  assert.equal(formatMessage(selection.summary, 'en'), 'Shown 1 · Matches 2 · Total 3 · Files parsed 2/3');
  assert.equal(formatMessage(selection.summary, 'ru'), 'Показано 1 · Совпадений 2 · Всего 3 · Разобрано файлов 2/3');
  assert.deepEqual(selection.groups.map(group => group.file.path), ['pkg/b.vr']);
  assert.equal(lintPage(report, 'missing', 3).groups.length, 0);
});

test('project location searches use one-based positions before paging and omit unlocated findings', () => {
  const base = { rule: 'unused-import', severity: 2, message: 'Unused mount', position: null, edits: [] };
  const first = { ...base, position: { line: 6, character: 50 } };
  const second = { ...base, position: { line: 5, character: 63 } };
  const file = { path: 'src/one.vr', parsed: false, source_hash: 'a', findings: [base, first, second] };
  const report = { schema_version: 1, files: [file] };
  const page = lintPage(report, 'src/one.vr:6:64 unused-import', 1);
  assert.equal(page.count, '1/4');
  assert.deepEqual(page.groups, [{ file, findings: [second] }]);
  assert.deepEqual(lintReports(page, '/root'), ['Warning unused-import · src/one.vr:6:64\nUnused mount']);
  assert.equal(lintPage(report, '7:51', 1).count, '1/4');
  assert.equal(lintPage(report, '1:1', 1).count, '0/4');
});

test('project phrases filter individual findings before counting, paging and copying', () => {
  const finding = { rule: 'unused-import', severity: 2, message: 'Unused mount', position: null, edits: [],
    suggestion: 'Remove the mount' };
  const report: LintReport = { schema_version: 1, files: [
    { path: 'src/a.vr', source_hash: 'a', parsed: true, findings: [
      { ...finding, message: 'Unused module mount' }, finding,
    ] },
    { path: 'src/b.vr', source_hash: 'b', parsed: true, findings: [finding, { ...finding, severity: 1 }] },
  ] };
  for (const query of ['  ', '"', '""', '"  "']) assert.equal(lintPage(report, query, 1).count, '4');
  assert.equal(lintPage(report, 'mount   SRC/  unused', 1, 2).count, '3/4');
  assert.equal(lintPage(report, 'src/ "unused mou', 1, 2).count, '2/4');
  assert.equal(lintPage(report, '"mount unused"', 1).count, '0/4');
  assert.equal(lintPage(report, '"mount remove"', 1).count, '0/4');
  const query = '"the mount"  SRC\\  "Unused mount"';
  const first = lintPage(report, query, 1, 2);
  assert.deepEqual([first.count, first.shown], ['2/4', 1]);
  assert.deepEqual(first.groups, [{ file: report.files[0], findings: [finding] }]);
  const text = 'Warning unused-import · src/a.vr\nUnused mount\n\nSuggested action\n• Remove the mount';
  assert.deepEqual(lintReports(first, '/root'), [text]);
  assert.deepEqual(lintReports(lintPage(report, query, 2, 2), '/root'), [text, text.replace('a.vr', 'b.vr')]);
});

test('one unreported parse failure is an error and cannot become a clean inspection', () => {
  const file = { path: 'src/broken.vr', source_hash: 'abc', parsed: false, findings: [] };
  const report: LintReport = { schema_version: 1, files: [file] };
  const all = lintPage(report, '', 60);
  assert.deepEqual([all.total, all.matched, all.shown, all.parsed, all.count, all.empty], [1, 1, 1, 0, '1', null]);
  assert.deepEqual(lintPage(report, 'SRC\\broken.vr parse-error', 60, 1).groups, [{ file, findings: [null] }]);
  assert.equal(lintPage(report, 'could not be parsed', 60).count, '1/1');
  for (const hidden of [lintPage(report, '', 60, 2), lintPage(report, 'absent', 60)]) {
    assert.deepEqual([hidden.count, hidden.shown, hidden.parsed, hidden.groups], ['0/1', 0, 0, []]);
    assert.equal(hidden.empty?.key, 'No matching findings');
  }
  const clean = lintPage({ ...report, files: [{ ...file, parsed: true }] }, '', 60);
  assert.equal(clean.count, '0');
  assert.equal(clean.empty?.key, 'No findings in saved sources');
});

test('all levels combine with literal search and retain text rules and each real parser error exactly once', () => {
  const levels = ['parse-error', 'todo-in-code', 'spacing', 'style'].map((rule, index) =>
    ({ rule, severity: index + 1, message: 'Issue [a.b]', position: null, edits: [] }));
  const file = { path: 'a.vr', source_hash: 'one', parsed: false, findings: [...levels, levels[0]] };
  const second = { ...file, path: 'b.vr', source_hash: 'two', findings: [levels[1]] };
  const report = { schema_version: 1, files: [file, second] };
  const first = lintPage(report, '', 5);
  assert.deepEqual(first.groups, [{ file, findings: file.findings }]);
  assert.deepEqual([first.total, first.matched, first.shown, first.parsed], [7, 7, 5, 0]);
  assert.deepEqual(lintPage(report, '', 7).groups[1], { file: second, findings: [null, levels[1]] });
  for (const entry of levels) {
    const page = lintPage(report, 'ISSUE [a.b] a.vr', 1, entry.severity);
    assert.deepEqual(page.groups, [{ file, findings: [entry] }]);
    assert.equal(page.count, entry.severity === 1 ? '2/7' : '1/7');
  }
  assert.equal(lintPage(report, 'parse-error', 1, 1).count, '3/7');
  assert.equal(lintPage(report, 'parse-error', 1, 2).count, '0/7');
  assert.equal(lintPage(report, '.*', 1).count, '0/7');
});

function lintShell() {
  const { document, window } = parseHTML(readFileSync(new URL('../index.html', import.meta.url), 'utf8'));
  Object.assign(globalThis, { document, NodeFilter, Node: window.Node, Element: window.Element, CustomEvent: window.CustomEvent });
  initializeLanguage();
  setLocale('en');
  return { document, window };
}

test('saved coverage remains available across project filters and pages and clears on a new report', () => {
  const { document, window } = lintShell();
  const first = { path: 'a.vr', source_hash: 'a', parsed: false, findings: [] };
  const second = { ...first, path: '<img>.vr', source_hash: 'b' };
  const clean = { ...first, path: 'clean.vr', source_hash: 'c', parsed: true };
  const report = { schema_version: 1, files: [first, clean, second] };
  const details = document.getElementById('lint-unparsed') as HTMLDetailsElement;
  const controls = document.getElementById('lint-filters')!;
  const link = (file: typeof first) => {
    const button = document.createElement('button');
    button.textContent = file.path;
    return button;
  };
  lintCoverage(details, report, link);
  assert.equal(details.hidden, false);
  assert.equal(details.textContent, 'Files that could not be parsed (2)');
  let page = lintPage(report, '', 1);
  const { query, severity } = diagnosticFilterControls(controls, () => {
    page = lintPage(report, query.value, 1, Number(severity.value));
  });
  assert.equal(page.shown, 1);
  severity.options[2].selected = true;
  severity.dispatchEvent(new window.Event('change'));
  assert.equal(page.count, '0/2');
  details.open = true;
  details.ontoggle?.(new window.Event('toggle'));
  assert.deepEqual([...details.querySelectorAll('button')].map(button => button.textContent), [first.path, second.path]);
  assert.equal(details.querySelector('img'), null);
  setLocale('ru');
  assert.equal(severity.options[2].textContent, 'Предупреждение');
  assert.equal(details.querySelector('summary')?.textContent, 'Не удалось разобрать файлы (2)');
  controls.querySelector('button')!.click();
  assert.equal(page.count, '2');
  query.value = 'разобрать';
  query.dispatchEvent(new window.Event('input'));
  assert.equal(page.count, '2/2');
  assert.equal(details.open, true);
  lintCoverage(details, { ...report, files: [clean] }, link);
  assert.ok(details.hidden);
  assert.equal(details.textContent, '');
  lintCoverage(details, report, link);
  lintCoverage(details, null, link);
  assert.equal(details.ontoggle, null);
  assert.ok(details.hidden);
  setLocale('en');
});

test('suggestion terms match only their own finding and combine with severity, path and pagination', () => {
  const item = { rule: 'unused-import', severity: 2, message: 'Unused mount', position: null, edits: [] };
  const advice = { ...item, suggestion: 'Remove <Widget> from the mount' };
  const report: LintReport = { schema_version: 1, files: [
    { path: 'src/a.vr', source_hash: 'a', parsed: true, findings: [item, advice, { ...advice, severity: 3 }, advice] },
  ] };
  const page = lintPage(report, 'src/a.vr UNUSED remove <WIDGET>', 1, 2);
  assert.deepEqual([page.count, page.shown, page.groups[0].findings], ['2/4', 1, [advice]]);
  assert.equal(lintPage(report, 'remove', 60, 3).count, '1/4');
  assert.equal(lintPage(report, 'remove', 60, 1).count, '0/4');
  assert.equal(lintPage(report, 'unused', 60).count, '4/4');
});

test('lint guidance is accessible plain text and cannot introduce an edit or duplicate the message', () => {
  const { document } = lintShell();
  const item: LintFinding = { rule: 'parse-error', severity: 1, message: 'Unexpected token', position: null, edits: [] };
  const suggestion = 'Use <img src=x> {name}\n  Error';
  let index = 0;
  function show(finding: LintFinding | null) {
    const entry = document.createElement('button');
    entry.textContent = finding?.message ?? 'Source could not be parsed';
    const row = lintRow(entry, finding, ++index, () => document.createElement('button'));
    document.getElementById('lint-results')!.append(row);
    return { entry, row };
  }
  const { entry, row } = show({ ...item, suggestion });
  const details = row.querySelector('dl')!;
  assert.equal(document.getElementById(entry.getAttribute('aria-describedby')!), details);
  assert.equal(details.querySelector('dt')?.textContent, 'Suggested action');
  assert.equal(details.querySelector('dd')?.textContent, suggestion);
  assert.equal(row.querySelector('img'), null);
  assert.equal(row.querySelectorAll('button').length, 1);
  assert.equal(entry.textContent, item.message);
  setLocale('ru');
  assert.equal(document.getElementById('lint-filter')?.getAttribute('placeholder'), 'Файл, правило, сообщение или рекомендация');
  assert.equal(details.querySelector('dt')?.textContent, 'Рекомендация');
  assert.equal(details.querySelector('dd')?.textContent, suggestion);
  for (const hidden of [null, item, { ...item, suggestion: '\n ' }, { ...item, suggestion: ' Unexpected token ' }]) {
    const result = show(hidden);
    assert.equal(result.row.querySelector('dl'), null);
    assert.equal(result.entry.hasAttribute('aria-describedby'), false);
    assert.equal(result.row.querySelectorAll('button').length, 1);
  }
  const end = { line: 0, character: 2 };
  const actionable = show({ ...item, suggestion, edits: [{ range: { start: end, end }, newText: ')' }] });
  assert.equal(actionable.row.querySelectorAll('button').length, 2);
  assert.notEqual(actionable.row.querySelector('dl')?.id, details.id);
  setLocale('en');
});

test('saved lint reports preserve file and row order, parser coverage, positions and distinct guidance', () => {
  lintShell();
  const advice: LintFinding = {
    rule: 'todo-in-code', severity: 2, position: { line: 1, character: 4 },
    message: 'Issue <Widget>', suggestion: '  Replace file:///root/mod.vr with <Action>  ',
    edits: [{ newText: 'private replacement' }],
  };
  const error = { ...advice, rule: 'parse-error', severity: 1, message: 'Syntax', suggestion: ' Syntax ', position: null };
  const report: LintReport = { schema_version: 1, files: [
    { path: 'z.vr', source_hash: 'secret', parsed: false, findings: [advice] },
    { path: 'src\\a.vr', source_hash: 'hidden', parsed: false, findings: [error, error, advice] },
    { path: '../outside.vr', source_hash: 'hidden', parsed: true, findings: [{ ...advice, severity: 7 }] },
  ] };
  const first = lintPage(report, '', 4);
  const warning = 'Warning todo-in-code · z.vr:2:5\nIssue <Widget>\n\nSuggested action\n• Replace mod.vr with <Action>';
  const syntax = 'Error parse-error · src/a.vr\nSyntax';
  assert.deepEqual(lintReports(first, '/root'), [
    'Error parse-error · z.vr\nSource could not be parsed', warning, syntax, syntax,
  ]);
  assert.deepEqual(lintReports(lintPage(report, 'replace <widget>', 2, 2), '/root'),
    [warning, warning.replace('z.vr', 'src/a.vr')]);
  assert.deepEqual(lintReports(lintPage(report, 'absent', 60), '/root'), []);
  assert.deepEqual(lintReports(lintPage(report, 'outside', 60), '/root'),
    [warning.replace('Warning', 'Information').replace('z.vr', 'File path unavailable')]);
  setLocale('ru');
  assert.deepEqual(lintReports(lintPage(report, 'разобрать', 60), '/root'),
    ['Ошибка parse-error · z.vr\nНе удалось разобрать исходник']);
  assert.deepEqual(lintReports(lintPage(report, 'z.vr', 60, 2), '/root'),
    ['Предупреждение todo-in-code · z.vr:2:5\nIssue <Widget>\n\nРекомендация\n• Replace mod.vr with <Action>']);
  setLocale('en');
});

test('visible reports reject inactive or retired pages, recover after denial and replace the saved selection', async () => {
  const { document, window } = lintShell();
  const app = document.getElementById('app')!;
  app.hidden = false;
  app.removeAttribute('inert');
  const panel = document.getElementById('diagnostics-panel')!;
  panel.hidden = false;
  const controls = document.getElementById('lint-filters')!;
  const writes: string[] = [], notices: string[] = [], announcements: string[] = [];
  let writing: Promise<void> | undefined;
  const copy = visibleDiagnosticActions(controls, 'lint-copy-visible', {
    iconButton(_, label, action) {
      const button = document.createElement('button');
      setAttribute(button, 'aria-label', label);
      button.addEventListener('click', () => { writing = action(); });
      return button;
    },
    notice: message => notices.push(t(message)),
    announce: message => announcements.push(t(message)),
  });
  const button = document.getElementById('lint-copy-visible') as HTMLButtonElement;
  const query = controls.querySelector('input')!;
  assert.match(query.title, /double quotes/);
  function click() { button.dispatchEvent(new window.Event('click')); return writing; }
  const saved = Object.getOwnPropertyDescriptor(globalThis, 'navigator');
  let denied = true;
  const clipboard = { async writeText(text: string) {
    if (denied) throw Error('private');
    writes.push(text);
  } };
  Object.defineProperty(globalThis, 'navigator', { configurable: true, value: { clipboard } });
  try {
    let current = true;
    const page = (name: string) => lintPage({ schema_version: 1, files: [
      { path: name, parsed: false, source_hash: 'secret', findings: [] },
    ] }, '', 60);
    const first = page('first.vr');
    assert.ok(button.disabled);
    const entry = document.createElement('button');
    copy.show([entry], () => current, () => lintReports(first, ''));
    assert.ok(button.disabled);
    await click();
    copy.setActive(true);
    assert.equal(button.disabled, false);
    await click();
    assert.match(notices.at(-1)!, /Check clipboard access/);
    assert.equal(button.hasAttribute('aria-busy'), false);
    denied = false;
    await click();
    assert.deepEqual(writes, ['Error parse-error · first.vr\nSource could not be parsed']);
    panel.hidden = true;
    await click();
    panel.hidden = false;
    copy.setActive(false);
    assert.ok(button.disabled);
    await click();
    copy.setActive(true);
    current = false;
    await click();
    copy.clear();
    assert.ok(button.disabled);
    await click();
    copy.show([], () => true, () => { throw Error('empty page'); });
    assert.ok(button.disabled);
    await click();
    assert.equal(writes.length, 1);
    assert.deepEqual(announcements, ['Diagnostics copied (1)']);
    const second = page('new.vr');
    copy.show([entry], () => true, () => lintReports(second, ''));
    setLocale('ru');
    assert.match(query.title, /двойные кавычки/);
    assert.equal(query.getAttribute('aria-description'), query.title);
    assert.equal(button.getAttribute('aria-label'), 'Скопировать видимые сообщения');
    await click();
    assert.equal(writes[1], 'Ошибка parse-error · new.vr\nНе удалось разобрать исходник');
    assert.equal(announcements[1], 'Скопировано сообщений (1)');
    app.setAttribute('inert', '');
    await click();
    app.removeAttribute('inert');
    controls.remove();
    await click();
    assert.equal(writes.length, 2);
  } finally {
    if (saved) Object.defineProperty(globalThis, 'navigator', saved);
    else Reflect.deleteProperty(globalThis, 'navigator');
    setLocale('en');
  }
});
