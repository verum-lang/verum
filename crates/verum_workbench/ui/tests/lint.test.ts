import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import { NodeFilter, parseHTML } from 'linkedom';
import { formatMessage, initializeLanguage, setLocale } from '../src/i18n.ts';
import { diagnosticFilterControls } from '../src/diagnostics.ts';
import { lintCoverage, lintPage, lintRow, type LintFinding, type LintReport } from '../src/lint.ts';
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
