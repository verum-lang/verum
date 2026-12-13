import test from 'node:test';
import assert from 'node:assert/strict';
import { parseHTML } from 'linkedom';
import {
  currentSuggestedAction,
  diagnosticContext,
  formatRelatedLocation,
  rangeOffsets,
  renderDiagnosticExplanation,
  renderDiagnosticTooltip,
  stderrDiagnosticLinks,
  stderrSourceRange,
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

test('stderr links preserve help and navigate literal workspace paths only on click', () => {
  const { document } = parseHTML('<html></html>');
  const requests: string[] = [], targets: unknown[] = [];
  const text = [
    '\x1b[31merror<E310>\x1b[0m: value used after move',
    '  moved at: 313', '  used at: 341', '  help: affine values cannot be used after being moved',
    '  \x1b[34m-->\x1b[0m /work tree/src/next duplicate.vr:12:19',
    '   │', '12 │     let ignored = next.call(first).await;', '   │                   ^^^^^^^^^^^^^^^^',
    '  --> src/другой файл.vr:2:4',
    'warning<W0319>: unused', '  --> src/next duplicate.vr:12:19',
    'error<E310>: repeated', '  --> src/next duplicate.vr:13:5',
  ].join('\r\n');
  const links = stderrDiagnosticLinks(document, text, code => requests.push(code), {
    workspaceRoot: '/work tree', receipt: { kind: 'run', path: 'src/next duplicate.vr' },
    navigate: location => targets.push(location),
  })!;
  const buttons = Array.from(links.querySelectorAll<HTMLButtonElement>('.stderr-location'));
  assert.deepEqual(buttons.map(b => b.textContent), ['src/next duplicate.vr:12:19', 'src/другой файл.vr:2:4', 'src/next duplicate.vr:13:5']);
  assert.ok(buttons.every(b => b.type === 'button' && b.getAttribute('aria-label')?.includes(b.textContent!)));
  assert.equal(links.querySelector('a, [onclick]'), null);
  assert.deepEqual(targets, []);
  assert.deepEqual(requests, []);
  buttons[1].click();
  assert.deepEqual(targets, [{ path: 'src/другой файл.vr', line: 2, column: 4 }]);
  assert.deepEqual(requests, []);
  const help = Array.from(links.querySelectorAll<HTMLButtonElement>('.diagnostic-code-button'));
  assert.deepEqual(help.map(b => b.textContent), ['E310', 'W0319']);
  help[1].click();
  assert.deepEqual(requests, ['W0319']);
  assert.equal(targets.length, 1);
});

test('stderr rejects unscoped, ambiguous, malformed and external locations without losing code help', () => {
  const { document } = parseHTML('<html></html>');
  const never = () => assert.fail('no automatic navigation');
  const options = { workspaceRoot: '/repo', receipt: { kind: 'run' as const, path: 'entry.vr' }, navigate: never };
  const invalid = [
    '../entry.vr:1:1', 'src/../../entry.vr:1:1', '/repo/../entry.vr:1:1', '/repo2/entry.vr:1:1',
    '/outside/entry.vr:1:1', '//repo/entry.vr:1:1', '/repo//entry.vr:1:1', 'src//entry.vr:1:1',
    'file:///repo/entry.vr:1:1', 'https://other/a.vr:1:1', 'C:\\src\\entry.vr:1:1', 'src\\..\\entry.vr:1:1',
    'src/%2e%2e/a.vr:1:1', '.verum-studio/runs/a.vr:1:1', 'src/\x1b[32ma.vr:1:1', 'a\u202eb.vr:1:1',
    'x\0.vr:1:1', 'x.txt:1:1', 'x.vr:0:1', 'x.vr:1:0', 'x.vr:1:9007199254740992',
    'x.vr:-1:1', 'x.vr:1', 'x.vr:1:2:3', 'x.vr:1:2 y.vr:3:4', 'x.vr:1:2 trailing',
    '--> x.vr:1:2', '<no source location attached to this diagnostic>',
  ];
  const text = ['  --> entry.vr:1:1', 'error<E0801>: test', ...invalid.map(loc => '  --> ' + loc),
    'unrelated output', '  --> entry.vr:1:1'].join('\n');
  const links = stderrDiagnosticLinks(document, text, never, options)!;
  assert.equal(links.childElementCount, 1);
  assert.equal(links.textContent, 'E0801');
  assert.equal(stderrDiagnosticLinks(document, 'error: test\n  --> entry.vr:1:1', never, { ...options, workspaceRoot: '' }), null);
});

test('only the exact check snapshot in the recorded source directory maps to the entry', () => {
  const { document } = parseHTML('<html></html>');
  const receipt = { kind: 'check' as const, path: 'src/main file.vr', check_snapshot: '.verum-workbench-abc123.vr' };
  const text = ['error<E404>: unknown field', '  --> /repo/src/.verum-workbench-abc123.vr:2:8',
    '  --> other/.verum-workbench-abc123.vr:4:5', '  --> src/.verum-workbench-xyz987.vr:6:9'].join('\n');
  const never = () => assert.fail('no automatic navigation');
  const controls = { workspaceRoot: '/repo', receipt, navigate: never };
  const links = stderrDiagnosticLinks(document, text, never, controls)!;
  assert.equal(links.querySelector('.stderr-location')?.textContent, 'src/main file.vr:2:8');
  assert.equal(links.childElementCount, 2);
  for (const candidate of [{ ...receipt, kind: 'run' as const }, { ...receipt, check_snapshot: undefined },
    { ...receipt, path: 'src/../main.vr' }]) {
    assert.equal(stderrDiagnosticLinks(document, text, never, { ...controls, receipt: candidate })!.textContent, 'E404');
  }
});

test('stderr scalar columns become exact UTF-16 cursors, without clamping or crossing revisions', () => {
  const receipt = { path: 'entry.vr', source_hash: 'original' };
  const range = (line: number, column: number, path = receipt.path, hash = receipt.source_hash) =>
    stderrSourceRange(receipt, { path: receipt.path, line, column }, path, hash, 'one\r\n😀éx\n');
  assert.deepEqual(range(2, 3), { start: { line: 1, character: 3 }, end: { line: 1, character: 3 } });
  assert.deepEqual(range(2, 4)?.start, { line: 1, character: 4 });
  assert.deepEqual(range(3, 1)?.start, { line: 2, character: 0 });
  assert.equal(range(2, 5), null);
  assert.equal(range(4, 1), null);
  assert.equal(range(2, 1, 'other.vr'), null);
  assert.equal(range(2, 1, receipt.path, 'edited'), null);
});

test('source links and explanations have independent limits and exact Windows workspace boundaries', () => {
  const { document } = parseHTML('<html></html>');
  const text = ['error<E100>: test', '  --> C:\\repo-copy\\bad.vr:1:1', '  --> D:\\repo\\bad.vr:1:1',
    ...Array.from({ length: 10 }, (_, n) => '  --> C:\\repo\\source dir\\a.vr:1:' + (n + 1)),
    ...Array.from({ length: 10 }, (_, n) => 'error<E' + (101 + n) + '>: test')].join('\n');
  const never = () => assert.fail('no automatic actions');
  const links = stderrDiagnosticLinks(document, text, never, {
    workspaceRoot: 'C:\\repo', receipt: { kind: 'run', path: 'entry.vr' }, navigate: never,
  })!;
  assert.equal(links.querySelectorAll('.diagnostic-code-button').length, 8);
  assert.deepEqual(Array.from(links.querySelectorAll('.stderr-location'), b => b.textContent),
    Array.from({ length: 8 }, (_, n) => 'source dir/a.vr:1:' + (n + 1)));
});

function clickedStderrRange(stderr: string, source: string, kind: 'check' | 'run' | 'proof' = 'run',
  hash = 'checked', path = 'src/importer.vr') {
  const { document } = parseHTML('<html></html>');
  const receipt = { path, kind, source_hash: 'checked', check_snapshot: '.verum-workbench-abc123.vr' };
  const ranges: ReturnType<typeof stderrSourceRange>[] = [];
  const links = stderrDiagnosticLinks(document, stderr, () => assert.fail('unexpected explanation'), {
    workspaceRoot: '/work tree', receipt,
    navigate(location) {
      ranges.push(stderrSourceRange(receipt, location, receipt.path, hash, source));
    },
  })!;
  const targets = Array.from(links.querySelectorAll<HTMLButtonElement>('.stderr-location'))
    .filter(button => button.textContent?.startsWith(receipt.path + ':'));
  assert.equal(targets.length, 1);
  assert.deepEqual(ranges, []);
  targets[0].click();
  assert.equal(ranges.length, 1);
  return ranges[0];
}

test('complete check and run snippets select exactly the primary span of the recorded entry', () => {
  const row = '            Result.Ok(amount) => amounts.push(false),';
  const source = '\n'.repeat(11) + ['        let token = field.trim();', '        match token.parse_int() {',
    row, '            Result.Err(_) => return Result.Err(amounts.len() + 1),', '        }'].join('\n');
  for (const kind of ['check', 'run'] as const) {
    const file = kind === 'check' ? '.verum-workbench-abc123.vr' : 'importer.vr';
    const stderr = [
      "error<E400>: Type mismatch: expected 'Int', found 'Bool'",
      '  --> /work tree/src/' + file + ':14:47',
      '   │',
      '12 │         let token = field.trim();',
      '13 │         match token.parse_int() {',
      '14 │ ' + row,
      '   │                                               ^^^^^',
      '15 │             Result.Err(_) => return Result.Err(amounts.len() + 1),',
      '16 │         }',
      '   │',
      '  help: Convert bool to integer: if value { 1 } else { 0 }',
    ].join('\n');
    const range = clickedStderrRange(stderr, source, kind)!;
    assert.deepEqual(range, { start: { line: 13, character: 46 }, end: { line: 13, character: 51 } });
    assert.equal(row.slice(range.start.character, range.end.character), 'false');
    assert.equal(clickedStderrRange(stderr, source, kind, 'edited'), null);
  }
});

test('colored gutters preserve tabs and count scalars on both sides of UTF-16 boundaries', () => {
  const blue = (s: string) => '\x1b[1;34m' + s + '\x1b[0m';
  const row = '😀\tΩ🙂x', source = '\r\n'.repeat(8) + 'first\r\n' + row + '\r\n';
  const stderr = [
    'warning<W0319>: unused', '  ' + blue('-->') + ' src/importer.vr:10:4',
    '  ' + blue(' │'), blue(' 9') + blue(' │ ') + 'first', blue('10') + blue(' │ ') + row,
    '  ' + blue(' │ ') + ' \t \x1b[31m^^\x1b[0m unused expression', '  ' + blue(' │'),
  ].join('\r\n');
  const range = clickedStderrRange(stderr, source)!;
  assert.deepEqual(range, { start: { line: 9, character: 4 }, end: { line: 9, character: 7 } });
  assert.equal(row.slice(range.start.character, range.end.character), '🙂x');
  for (const changed of [stderr.replace(' \t ', '   '), stderr.replace('^^', '^^^'),
    stderr.replace('Ω', '\x1b[31mΩ\x1b[0m'), stderr.replace('Ω', 'Ο')]) {
    const point = clickedStderrRange(changed, source)!;
    assert.deepEqual(point.end, point.start);
  }
});

test('a collapsed borrow diagnostic selects the conflicting token after a supplementary scalar', () => {
  // Captured from verum check with the workspace root normalized.
  const source = [
    'fn keep(mut x: Int) -> Int {',
    '    let saved = &x;',
    '    let a = 1;',
    '    let b = a + 1;',
    '    let c = b + 1;',
    '    let d = c + 1;',
    '    let e = d + 1;',
    '    let f = e + 1;',
    '    let g = f + 1;',
    '    print("🌍"); x = g;',
    '    *saved',
    '}',
    '',
    'fn main() { print(keep(3)); }',
    '',
  ].join('\n');
  const output = [
    '    Checking src/моя схема.vr',
    'error<E310>: cannot borrow `x` as mutable because it is already borrowed as immutable',
    '  --> /work tree/src/моя схема.vr:10:17',
    '   │',
    ' 1 │ fn keep(mut x: Int) -> Int {',
    ' 2 │     let saved = &x;',
    '   │                 -- previous immutable borrow occurs here',
    ' 3 │     let a = 1;',
    ' 4 │     let b = a + 1;',
    '...',
    ' 8 │     let f = e + 1;',
    ' 9 │     let g = f + 1;',
    '10 │     print("🌍"); x = g;',
    '   │                 ^',
    '11 │     *saved',
    '12 │ }',
    '   │',
    'error: compilation failed with 1 error',
  ].join('\n');
  const reveal = (text: string, hash = 'checked') =>
    clickedStderrRange(text, source, 'check', hash, 'src/моя схема.vr');
  const start = { line: 9, character: 17 };
  const expected = { start, end: { line: 9, character: 18 } };
  const selected = reveal(output)!;
  assert.deepEqual(selected, expected);
  const offsets = rangeOffsets(source, selected)!;
  assert.equal(source.slice(offsets.from, offsets.to), 'x');
  assert.deepEqual(reveal(output.replace('...', '\x1b[34m...\x1b[0m')), expected);
  assert.equal(reveal(output, 'changed'), null);

  // Only a complete renderer gap may separate two numbered windows.
  for (const changed of [
    output.replace('...\n', ''), output.replace('...', ' ...'), output.replace('...', '...\n...'),
    output.replace('...', ' 5 │ blank\n 6 │ blank\n...'), output.replace('...', '...\n 4 │ duplicate'),
    output.replace('...\n 8', '...\n   │ ^\n 8'), output.replace(' 1 │', '...\n 1 │'),
    output.replace('12 │ }', '12 │ }\n...'), output.replace('   │\nerror:', '...\nerror:'),
  ]) assert.deepEqual(reveal(changed), { start, end: start }, changed);
});

test('incomplete, unrelated, ambiguous or edited snippets keep the original point', () => {
  const row = '    let x: Bool = 42; print(x);', source = 'fn main() {\n' + row + '\n}\n';
  const header = 'error<E400>: Type mismatch\n  --> src/importer.vr:2:19\n';
  const gutter = '  │', numbered = '2 │ ' + row, mark = '  │ ' + ' '.repeat(18) + '^^';
  const valid = [gutter, numbered, mark, gutter].join('\n');
  const point = { line: 1, character: 18 };
  assert.deepEqual(clickedStderrRange(header + valid, source), { start: point, end: { line: 1, character: 20 } });
  assert.deepEqual(clickedStderrRange(header + valid, source, 'proof'), { start: point, end: point });
  for (const invalid of [
    '', numbered + '\n' + mark, 'user output\n' + valid, '  help: try this\n' + valid,
    valid.replace(row, 'fn bad() {provide Missing = () in {}}'),
    valid.replace(row, row + ' '), valid.replace('print(x);', 'pri…'), valid.replace('2 │', '3 │'),
    valid.replace('2 │', ' 2 │'), valid.replace('2 │', '2 |'), valid.replace(gutter, '   │'),
    valid.replace(mark, mark.slice(1)), valid.replace(mark, mark + ' ^^'), valid.replace(mark, mark + '\n' + mark),
    valid.replace(mark, mark.replace('^^', '--')), valid.replace(mark, mark.replace('^^', '^~')),
    valid.replace(mark, mark.replace('^^', '^'.repeat(row.length))), valid.replace(mark, '  --> src/other.vr:2:19\n' + mark),
    valid.replace(numbered, numbered + '\n' + numbered), valid.replace(mark, 'arbitrary text\n' + mark),
    valid.slice(0, -gutter.length), valid + '\n' + header + valid.replace('^^', '^'),
    valid + '\n' + header, valid + '\n' + header + valid.replace('42', '43'),
  ]) {
    assert.deepEqual(clickedStderrRange(header + invalid, source), { start: point, end: point }, invalid);
  }
});
