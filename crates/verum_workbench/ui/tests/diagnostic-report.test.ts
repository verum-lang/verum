import assert from 'node:assert/strict';
import test from 'node:test';
import { NodeFilter, parseHTML } from 'linkedom';
import { diagnosticCopyButton, diagnosticReport, diagnosticRow } from '../src/diagnostics.ts';
import { setAttribute, setLocale, setText } from '../src/i18n.ts';
import type { Diagnostic } from '../src/language.ts';

const range = { start: { line: 2, character: 4 }, end: { line: 2, character: 8 } };
const origin = { start: { line: 0, character: 0 }, end: { line: 1, character: 2 } };
const root = '/Users/member/private';
const finding: Diagnostic = {
  code: 'E407', severity: 1, range, source: 'sensitive producer metadata',
  message: 'Unexpected <value>\n  expected Int',
  data: { verum: { notes: ['first', '', 'second\n  indented'], help: ['use a number'] } },
  relatedInformation: [
    { location: { uri: 'file:///Users/member/private/src/a%20b.vr', range: origin }, message: 'declared here' },
    { location: { uri: 'file:///Users/member/private-copy/secret.vr', range }, message: 'other type' },
  ],
};

function row(diagnostic: Diagnostic, path: string, local = false) {
  const { document } = parseHTML('<html><body></body></html>');
  const element = document.createElement('div');
  element.textContent = 'hidden editor draft';
  return diagnosticRow(element, document.createElement('button'), diagnostic, path, local);
}

test('copy one dependency diagnostic with ordered context and one-based relative positions', () => {
  const report = diagnosticReport(row(finding, 'deps/util.vr'), root);
  assert.equal(report, [
    'Error E407 · deps/util.vr:3:5',
    'Unexpected <value>', '  expected Int', '',
    'Context', '• first', '• second', '  indented', '',
    'Suggested action', '• use a number', '',
    'Related locations', '• src/a b.vr:1:1 · declared here',
    '• File path unavailable:3:5 · other type',
  ].join('\n'));
  assert.doesNotMatch(report, /hidden editor draft|producer metadata|file:|private|secret/);
});

test('missing severity, missing code and numeric code zero follow the panel', () => {
  const info: Diagnostic = { message: 'check this', range: origin };
  assert.equal(diagnosticReport(row(info, 'main.vr', true), ''), 'Information · main.vr:1:1\ncheck this');
  assert.equal(diagnosticReport(row({ ...info, code: 0, severity: 2 }, 'src\\main.vr', true), ''),
    'Warning 0 · src/main.vr:1:1\ncheck this');
  assert.equal(diagnosticReport(row({ ...info, severity: 9 }, 'file:///C:/repo/src/demo.vr'), 'C:\\repo'),
    'Information · src/demo.vr:1:1\ncheck this');
});

test('unresolved locations never fall back to raw URIs or absolute paths', () => {
  for (const uri of [
    'file:///Users/member/private/../secret.vr',
    'file://other/Users/member/private/secret.vr',
    'file:///Users/member/private/secret%2Fname.vr',
    'file:///Users/member/private/%5csecret.vr',
    'file:///Users/member/private/%00secret.vr',
    'https://member:password@other/secret.vr?token=private',
    '/etc/secret.vr', '\\\\host\\secret.vr', 'C:\\private\\secret.vr', '../private/secret.vr',
  ]) {
    const diagnostic = {
      range, message: 'see file:///Users/member/private/src/ok.vr and file:///Users/member/secret.vr',
      relatedInformation: [{ location: { uri, range: origin }, message: 'other occurrence' }],
    };
    const report = diagnosticReport(row(diagnostic, uri), root);
    assert.ok(report.startsWith('Information · File path unavailable:3:5\n'), uri);
    assert.ok(report.endsWith('File path unavailable:1:1 · other occurrence'), uri);
    assert.match(report, /see src\/ok.vr and File path unavailable/);
    assert.doesNotMatch(report, /member|private|secret|file:|https:|password|token/);
  }
  assert.equal(diagnosticReport(row({ range, message: 'x' }, 'file:///home/user/private.vr'), ''),
    'Information · File path unavailable:3:5\nx');
});

function fixture() {
  const { document, window } = parseHTML('<html><body><aside role="alert" hidden></aside><p role="status"></p></body></html>');
  Object.assign(globalThis, { document, NodeFilter, Node: window.Node, Element: window.Element, CustomEvent: window.CustomEvent });
  setLocale('en');
  const alert = document.querySelector('aside')!, status = document.querySelector('p')!;
  const selected = row(finding, 'src/main.vr', true);
  let current = true;
  let completed: Promise<void> | undefined;
  const copy = diagnosticCopyButton(selected, root, {
    current: () => current,
    iconButton(name, label, action) {
      assert.equal(name, 'copy');
      const button = document.createElement('button');
      button.type = 'button';
      setAttribute(button, 'aria-label', label);
      setAttribute(button, 'data-tooltip', label);
      button.addEventListener('click', () => { completed = action(); });
      return button;
    },
    notice: message => { setText(alert, message); alert.hidden = false; },
    announce: message => setText(status, message),
  });
  document.body.append(copy);
  return { copy, alert, status, invalidate() { current = false; },
    click() { copy.click(); assert.ok(completed); return completed; } };
}

function clipboard(value: unknown) {
  Object.defineProperty(globalThis, 'navigator', { configurable: true, value: { clipboard: value } });
}

test('accessible copy uses the active locale and does not copy across revisions', async () => {
  const ui = fixture();
  const writes: string[] = [];
  clipboard({ async writeText(text: string) { writes.push(text); } });
  assert.equal(ui.copy.getAttribute('aria-label'), 'Copy diagnostic for ' + finding.message);
  assert.equal(ui.copy.getAttribute('data-tooltip'), 'Copy diagnostic');
  setLocale('ru');
  assert.equal(ui.copy.getAttribute('aria-label'), 'Скопировать сообщение «' + finding.message + '»');
  assert.equal(ui.copy.getAttribute('data-tooltip'), 'Скопировать сообщение');
  await ui.click();
  assert.equal(writes.length, 1);
  assert.ok(writes[0].startsWith('Ошибка E407 · src/main.vr:3:5'));
  assert.ok(writes[0].includes('Контекст\n• first'));
  assert.ok(writes[0].includes('Связанные места'));
  assert.equal(ui.status.textContent, 'Сообщение скопировано');
  assert.equal(ui.alert.hidden, true);
  ui.invalidate();
  await ui.click();
  assert.equal(writes.length, 1);
  assert.equal(ui.alert.hidden, false);
  assert.match(ui.alert.textContent!, /Диагностика обновилась/);
  setLocale('en');
});

test('unavailable or refused clipboard reports a visible localized error and allows retry', async () => {
  for (const denied of [undefined, { async writeText() { throw new Error('private browser details'); } }]) {
    const ui = fixture();
    clipboard(denied);
    await ui.click();
    assert.equal(ui.alert.hidden, false);
    assert.equal(ui.alert.textContent, 'Could not copy the diagnostic. Check clipboard access in your browser.');
    assert.equal(ui.status.textContent, '');
    assert.equal(ui.copy.hasAttribute('aria-busy'), false);
    let resolve!: () => void;
    let writes = 0;
    clipboard({ writeText() { writes++; return new Promise<void>(yes => { resolve = yes; }); } });
    const first = ui.click();
    await ui.click();
    assert.equal(ui.copy.getAttribute('aria-busy'), 'true');
    assert.equal(writes, 1);
    resolve(); await first;
    assert.equal(ui.copy.hasAttribute('aria-busy'), false);
    assert.equal(ui.status.textContent, 'Diagnostic copied');
  }
});

test('structured fix titles are searchable without indexing or copying replacement data', () => {
  const fix = { message: 'Use count', replacement: 'private code', range, uri: 'file:///elsewhere.vr' };
  const result = row({ ...finding, data: { verum: { suggestedFixes: [fix] } } }, 'report.vr');
  assert.match(result.text, /use count/);
  assert.match(diagnosticReport(result, root), /Use count/);
  for (const text of [result.text, diagnosticReport(result, root)]) {
    assert.doesNotMatch(text, /private code|elsewhere/);
  }
});
