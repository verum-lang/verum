import test from 'node:test';
import assert from 'node:assert/strict';
import { parseHTML } from 'linkedom';
import {
  currentSuggestedAction,
  diagnosticContext,
  formatRelatedLocation,
  renderDiagnosticExplanation,
  renderDiagnosticTooltip,
  stderrDiagnosticLinks,
  type Diagnostic,
  type DiagnosticExplanation,
  type SourceLocation,
} from '../src/language.ts';

const diagnostic: Diagnostic = {
  code: 'E312', message: 'reference outlives referent',
  range: { start: { line: 1, character: 3 }, end: { line: 1, character: 8 } },
};

test('compiler details retain their order and render source-derived messages as text', () => {
  const { document } = parseHTML('<html></html>');
  assert.equal(diagnosticContext(document, diagnostic), null);
  assert.equal(diagnosticContext(document, { ...diagnostic, data: { verum: { notes: [], help: [''] } } }), null);
  const context = diagnosticContext(document, { ...diagnostic, data: { verum: {
    notes: ['in collect<T>', '<a>source</a>'], help: ['return an owned value'],
  } } });
  assert.ok(context);
  assert.deepEqual([...context.children].map(node => [node.localName, node.textContent]), [
    ['dt', 'Context'], ['dd', 'in collect<T>'], ['dd', '<a>source</a>'],
    ['dt', 'Suggested action'], ['dd', 'return an owned value'],
  ]);
  assert.equal(context.querySelector('a'), null);
});

test('editor diagnostic tooltip renders clickable related spans, interactive code button, and context safely', () => {
  const { document } = parseHTML('<html></html>');
  const navigated: SourceLocation[] = [];
  const explained: string[] = [];

  const withRelated: Diagnostic = {
    code: 'E312',
    message: 'cannot establish the lifetime of references stored in `holder` after a possible write',
    range: { start: { line: 12, character: 4 }, end: { line: 12, character: 16 } },
    relatedInformation: [
      {
        location: {
          uri: 'file:///workspace/main.vr',
          range: { start: { line: 4, character: 2 }, end: { line: 4, character: 18 } },
        },
        message: 'this write could replace the stored reference',
      },
      {
        location: {
          uri: 'file:///workspace/lib/helper.vr',
          range: { start: { line: 8, character: 0 }, end: { line: 8, character: 12 } },
        },
        message: '<script>alert(1)</script> declared here',
      },
    ],
    data: { verum: { help: ['read before opaque mutation'] } },
  };

  const tooltip = renderDiagnosticTooltip(document, withRelated, {
    currentPath: 'main.vr',
    workspaceRoot: '/workspace',
    navigate: loc => navigated.push(loc),
    explain: code => explained.push(code),
  });

  // Interactive code button calls explain with diagnostic code
  const codeButton = tooltip.querySelector<HTMLButtonElement>('button.diagnostic-code-button');
  assert.ok(codeButton);
  assert.equal(codeButton.textContent, 'E312');
  assert.equal(codeButton.getAttribute('aria-label'), 'Explain diagnostic E312');
  codeButton.click();
  assert.deepEqual(explained, ['E312']);

  // Related spans show bare line:col for same-file and workspace-relative path for cross-file
  const relatedButtons = [...tooltip.querySelectorAll<HTMLButtonElement>('button.diagnostic-related-item')];
  assert.equal(relatedButtons.length, 2);
  assert.equal(relatedButtons[0].querySelector('.diagnostic-related-loc')?.textContent, '5:3');
  assert.equal(relatedButtons[1].querySelector('.diagnostic-related-loc')?.textContent, 'lib/helper.vr:9:1');
  assert.equal(relatedButtons[1].querySelector('.diagnostic-related-message')?.textContent, '<script>alert(1)</script> declared here');
  assert.equal(tooltip.querySelector('script'), null);

  relatedButtons[0].click();
  relatedButtons[1].click();
  assert.equal(navigated.length, 2);
  assert.equal(navigated[0].uri, 'file:///workspace/main.vr');
  assert.equal(navigated[1].uri, 'file:///workspace/lib/helper.vr');

  // Context section still renders alongside related spans
  assert.ok(tooltip.querySelector('dl.diagnostic-context'));
});

test('diagnostic explanation renderer formats rich, registry-only, and unknown payloads without HTML injection', () => {
  const { document } = parseHTML('<html></html>');

  const rich: DiagnosticExplanation = {
    not_found: false,
    source: 'explanation',
    code: 'E400',
    title: 'Type mismatch',
    description: 'First paragraph.\n\nSecond paragraph with <img src=x onerror=alert(1)>.',
    examples: [
      {
        description: 'Async callable passed to sync bound',
        code: 'async fn f() -> Int { 1 }',
        correct: 'fn f() -> Int { 1 }',
      },
    ],
    solutions: [
      {
        title: 'Pass a non-async callable',
        description: 'Use a concrete synchronous function.',
        code: '[1, 2].map(|x| x + 1)',
      },
    ],
    see_also: ['Computational properties'],
  };

  const dom = renderDiagnosticExplanation(document, rich);
  assert.equal(dom.querySelector('img'), null);
  assert.equal(dom.querySelectorAll('.explanation-description p').length, 2);
  assert.equal(dom.querySelectorAll('.explanation-example').length, 1);
  assert.equal(dom.querySelectorAll('.explanation-solution').length, 1);
  assert.equal(dom.querySelectorAll('.explanation-see-also li').length, 1);
  assert.ok(dom.textContent?.includes('fn f() -> Int { 1 }'));

  const registry = renderDiagnosticExplanation(document, {
    not_found: false,
    source: 'registry',
    category: 'type',
    code: 'E408',
    title: 'dependent value-argument arity mismatch',
    description: 'dependent value-argument arity mismatch (category: type).',
    examples: [],
    solutions: [],
    see_also: [],
  });
  assert.ok(registry.querySelector('.explanation-meta')?.textContent?.includes('type'));

  const missing = renderDiagnosticExplanation(document, {
    not_found: true,
    code: 'E9999',
    title: '',
    description: '',
    examples: [],
    solutions: [],
    see_also: [],
  });
  assert.ok(missing.textContent?.includes('E9999'));
});

test('formatRelatedLocation prefixes cross-file locations with workspace path and keeps same-file compact', () => {
  const range = { start: { line: 9, character: 3 }, end: { line: 9, character: 8 } };
  assert.equal(formatRelatedLocation('file:///ws/src/main.vr', range, 'src/main.vr', '/ws'), '10:4');
  assert.equal(formatRelatedLocation('file:///ws/src/helper.vr', range, 'src/main.vr', '/ws'), 'src/helper.vr:10:4');
  assert.equal(formatRelatedLocation('file:///other/ext.vr', range, 'src/main.vr', '/ws'), 'file:///other/ext.vr:10:4');
});

test('compiler edit titles are plain text and only local rows can request a review', () => {
  const { document } = parseHTML('<html></html>');
  const fix = { message: '<i>Use count</i>', replacement: 'count', range: diagnostic.range };
  const sibling = { ...fix, message: 'dependency', uri: 'file:///other.vr' };
  const issue = { ...diagnostic, data: { verum: { suggestedFixes: [fix, sibling] } } };
  const plain = diagnosticContext(document, issue)!;
  assert.equal(plain.querySelector('button, i'), null);
  const local = diagnosticContext(document, issue, item => {
    assert.equal(item, fix);
    const button = document.createElement('button'); button.textContent = item.message; return button;
  })!;
  assert.equal(local.querySelectorAll('button').length, 1);
  assert.equal(local.querySelector('button')!.textContent, fix.message);
  assert.equal(local.querySelector('i'), null);
  assert.ok(local.textContent?.includes('dependency'));
  assert.ok(!local.textContent?.includes('file:///'));
});

test('review needs one matching current UTF-16 edit including the exact replacement and target', () => {
  const revision = { source: '🚀 cout', path: 'report.vr' };
  const range = { start: { line: 0, character: 3 }, end: { line: 0, character: 7 } };
  const fix = { message: 'Use count', replacement: 'count: cout', range };
  const edit = { changes: { 'file:///repo/report.vr': [{ range, newText: fix.replacement }] } };
  const action = { title: fix.message, kind: 'quickfix', edit };
  const find = (items: Parameters<typeof currentSuggestedAction>[3]) =>
    currentSuggestedAction(revision, '/repo', fix, items);
  assert.equal(find([action]), action);
  assert.equal(find([]), null);
  assert.equal(find([action, action]), null);
  assert.equal(find([{ ...action, kind: 'refactor' }]), null);
  assert.equal(find([{ ...action, title: 'other' }]), null);
  assert.equal(find([{ ...action, disabled: {} }]), null);
  assert.equal(find([{ ...action, command: {} }]), null);
  const file = 'file:///repo/report.vr';
  assert.equal(find([{ ...action, edit: { changes: { [file]: [{ range, newText: 'count' }] } } }]), null);
  assert.equal(find([{ ...action, edit: { changes: { 'file:///repo/other.vr': edit.changes[file] } } }]), null);
  assert.equal(find([{ ...action, edit: { changes: { [file]: [...edit.changes[file], ...edit.changes[file]] } } }]), null);
  assert.equal(currentSuggestedAction(revision, '/repo', { ...fix, range: { ...range, start: { line: 0, character: 1 } } }, [action]), null);
  assert.equal(currentSuggestedAction(revision, '/repo', { ...fix, uri: file }, [action]), null);
  assert.equal(currentSuggestedAction(revision, '/repo', { ...fix, range: {} as typeof range }, [action]), null);
});

test('recorded stderr offers exact, distinct lookups only after a click', () => {
  const { document } = parseHTML('<html></html>');
  const requests: string[] = [];
  const text = [
    '\x1b[31merror<E0801>\x1b[0m: unresolved witness',
    'error<E801>: ABI mismatch',
    '  error<E0801>: repeated',
    'warning<W0319>: unused',
    'error<M100>: macro',
    'user text error<E312>: later on the line',
    'error<E12345>: outside the code format',
    'error<E404 onclick="x">: bad',
    'error<E310> missing colon',
  ].join('\r\n');
  const links = stderrDiagnosticLinks(document, text, code => requests.push(code))!;
  const buttons = Array.from(links.querySelectorAll('button'));
  assert.deepEqual(buttons.map(b => b.textContent), ['E0801', 'E801', 'W0319', 'M100']);
  assert.ok(buttons.every(b => b.type === 'button' && b.getAttribute('aria-label')?.includes(b.textContent!)));
  assert.equal(links.querySelector('a, [onclick]'), null);
  assert.deepEqual(requests, []);
  buttons[1]!.click();
  buttons[0]!.click();
  assert.deepEqual(requests, ['E801', 'E0801']);
});

test('stderr shortcuts are bounded and ordinary text has none', () => {
  const { document } = parseHTML('<html></html>');
  const explain = () => assert.fail('no automatic lookups');
  assert.equal(stderrDiagnosticLinks(document, 'failure E404\nerror: no code', explain), null);
  const stderr = Array.from({ length: 100 }, (_, i) => 'error<E' + (100 + i) + '>: text').join('\n');
  const links = stderrDiagnosticLinks(document, stderr, explain)!;
  assert.equal(links.childElementCount, 8);
  assert.equal(links.lastElementChild!.textContent, 'E107');
});
