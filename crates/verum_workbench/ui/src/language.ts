import { isLibrarySource, libraryPath } from './library-source.ts';
import { m, setText, t } from './i18n.ts';
import { relativeVerumPath, type Receipt, type SourceMode } from './model.ts';
import { fileName, parentPath, workspaceFilePath, workspacePath } from './project-tree.ts';

export type Position = { line: number; character: number };
export type Range = { start: Position; end: Position };
export type FormattingOptions = { tabSize: number; insertSpaces: boolean };
export type SourceLocation = { uri: string; range: Range };
export type SuggestedEdit = { message: string; replacement: string; range: Range; uri?: string | null };
export type CodeActionItem = { title: string; kind?: string; edit?: unknown; command?: unknown; disabled?: unknown };
export type Diagnostic = { relatedInformation?: Array<{ location: SourceLocation; message: string }>; range: Range; severity?: number; message: string; source?: string; code?: string | number;
  data?: { verum?: { notes?: string[]; help?: string[]; suggestedFixes?: SuggestedEdit[] } };
};
export type DiagnosticExplanationExample = { description: string; code: string; correct?: string | null };
export type DiagnosticExplanationSolution = { title: string; description: string; code?: string | null };
export type DiagnosticExplanation = {
  not_found?: boolean;
  source?: 'explanation' | 'registry';
  category?: string;
  code: string;
  title: string;
  description: string;
  examples: DiagnosticExplanationExample[];
  solutions: DiagnosticExplanationSolution[];
  see_also: string[];
};

export function formatRelatedLocation(uri: string, range: Range, currentPath = '', workspaceRoot = ''): string {
  const pos = `${range.start.line + 1}:${range.start.character + 1}`;
  if (!uri) return pos;
  const relative = libraryPath(uri) ?? workspaceFilePath(uri, workspaceRoot);
  if (relative !== null) {
    return relative === currentPath ? pos : `${relative}:${pos}`;
  }
  if (!workspaceRoot && currentPath && uri.endsWith(`/${currentPath}`)) return pos;
  return `${uri}:${pos}`;
}

export function diagnosticCodeButton(doc: Document, code: string | number, onExplain: (code: string) => unknown): HTMLButtonElement {
  const codeText = String(code);
  const button = doc.createElement('button');
  button.type = 'button';
  button.className = 'diagnostic-code-button';
  button.textContent = codeText;
  const label = t(m('Explain diagnostic {code}', { code: codeText }));
  button.setAttribute('aria-label', label);
  button.title = label;
  button.addEventListener('click', event => {
    event.stopPropagation();
    onExplain(codeText);
  });
  return button;
}

type StderrSnippet = { text: string; width: number };
type StderrLocation = { path: string; line: number; column: number; snippet?: StderrSnippet };
type StderrNavigation = {
  workspaceRoot: string;
  receipt: Pick<Receipt, 'kind' | 'path' | 'check_snapshot'>;
  navigate: (location: StderrLocation) => unknown;
};

function stderrLocation(raw: string, { workspaceRoot, receipt }: StderrNavigation): StderrLocation | null {
  // The compiler colors the arrow only. Never strip control codes from filenames.
  const match = /^[ \t]*(?:\x1b\[[\d;]*m)*-->(?:\x1b\[[\d;]*m)* (.+\.vr):([1-9]\d*):([1-9]\d*)$/.exec(raw);
  if (!match) return null;
  const line = Number(match[2]), column = Number(match[3]);
  if (!Number.isSafeInteger(line) || !Number.isSafeInteger(column)) return null;
  let path = workspacePath(match[1], workspaceRoot);
  if (!path) return null;
  if (receipt.kind === 'check' && receipt.check_snapshot?.startsWith('.verum-workbench-')
    && receipt.check_snapshot === fileName(path) && path === [parentPath(receipt.path), receipt.check_snapshot].filter(Boolean).join('/')) {
    path = receipt.path;
  }
  if (relativeVerumPath(path) !== path || /[:<>?#\x7f-\x9f\u202a-\u202e\u2066-\u2069\ufffd]|%[\da-f]{2}/i.test(path)) return null;
  return { path, line, column };
}

const withoutSgr = (line: string) => line.replace(/\x1b\[[\d;]*m/g, '');

// Renderer::render_file_snippet frames the numbered rows with matching empty
// gutters. Only a complete block immediately after this arrow can refine it.
function stderrSnippet(lines: string[], index: number, location: StderrLocation): StderrSnippet | undefined {
  const gutter = withoutSgr(lines[index] ?? '');
  if (!/^ {2,}│$/.test(gutter)) return;
  const digits = gutter.length - 2, ellipsis = '...'.padStart(digits);
  let gap = false, row = 0, text = '', snippet: StderrSnippet | undefined;
  for (let i = index + 1; i < lines.length; i++) {
    const raw = lines[i], plain = withoutSgr(raw);
    if (plain === gutter) return !gap && String(row).length === digits ? snippet : undefined;
    // Renderer::compute_line_windows merges adjacent windows and single-line
    // holes. A padded ellipsis must separate two rows with at least two omitted.
    if (plain === ellipsis) {
      if (!row || gap) return;
      gap = true;
      continue;
    }
    const numbered = /^( *[1-9]\d*) │ (.*)$/.exec(plain);
    if (numbered) {
      const next = Number(numbered[1]);
      if (numbered[1].length !== digits || !Number.isSafeInteger(next)) return;
      if (row && (gap ? next - row < 3 : next !== row + 1)) return;
      gap = false;
      row = next;
      text = numbered[2];
      // The renderer colors the gutter, never the source text itself.
      if (!raw.endsWith(text) || text.endsWith('…') || /[\x00-\x08\x0b-\x1f\x7f-\x9f\ufffd]/.test(text)) return;
      continue;
    }
    if (gap || !row || !plain.startsWith(gutter + ' ')) return;
    const mark = /^([ \t]*)(\^+|-+)(?: [^^\x00-\x1f]+)?$/.exec(plain.slice(gutter.length + 1));
    if (!mark || !raw.includes(mark[2])) return;
    if (row !== location.line || mark[2][0] !== '^') continue;
    // The renderer emits one space per scalar before the span, preserving tabs.
    const padding = mark[1], width = mark[2].length;
    const mask = text.replace(/[^\t]/gu, ' ');
    if (snippet || padding.length !== location.column - 1 || !mask.startsWith(padding)
      || padding.length + width > mask.length) return;
    snippet = { text, width };
  }
}

// Compiler LineColSpan uses one-based Unicode scalar columns. The editor uses
// zero-based UTF-16 positions and would otherwise clamp an out-of-range column.
export function stderrSourceRange(receipt: Pick<Receipt, 'path' | 'source_hash'>, location: StderrLocation,
  path: string, hash: string, source: string): Range | null {
  if (path !== location.path || (path === receipt.path && hash !== receipt.source_hash)) return null;
  const line = location.line - 1, text = source.split(/\r\n|\r|\n/)[line];
  if (text === undefined) return null;
  let character = 0, column = 1;
  for (const scalar of text) {
    if (column === location.column) break;
    character += scalar.length; column++;
  }
  if (column !== location.column) return null;
  const start = { line, character };
  if (location.snippet?.text === text) {
    let remaining = location.snippet.width;
    for (const scalar of text.slice(character)) {
      character += scalar.length;
      if (--remaining === 0) return { start, end: { line, character } };
    }
  }
  return { start, end: start };
}

// Child output is untrusted. Keep the stream intact and offer bounded, explicit
// lookups and workspace navigation, never automatic actions or outcome changes.
export function stderrDiagnosticLinks(doc: Document, stderr: string, explain: (code: string) => unknown,
  navigation?: StderrNavigation) {
  const links = doc.createElement('div');
  links.className = 'stream-codes';
  const codes = new Set<string>(), locations = new Map<string, StderrLocation>();
  const lines = stderr.split(/\r?\n/);
  let inDiagnostic = false;
  for (const [index, raw] of lines.entries()) {
    const line = withoutSgr(raw);
    const header = /^[ \t]*(?:error|warning)(?:<([EWM]\d{3,4})>)?:/.exec(line);
    if (header) {
      inDiagnostic = true;
      const code = header[1];
      if (!code || codes.has(code) || codes.size === 8) continue;
      codes.add(code);
      const button = diagnosticCodeButton(doc, code, explain);
      button.dataset.focusKey = 'stderr-' + code;
      links.append(button);
      continue;
    }
    if (!navigation || !inDiagnostic) continue;
    // A multiline diagnostic can include indented notes before its first
    // location, and source gutters before locations in other files.
    if (!/^[ \t]*--> /.test(line)) {
      inDiagnostic = /^[ \t]*(?:[a-zA-Z][\w ]+: |(?:\d+[ \t]*)?[│|])/.test(line);
      continue;
    }
    const location = stderrLocation(raw, navigation);
    if (!location) continue;
    const label = location.path + ':' + location.line + ':' + location.column;
    const previous = locations.get(label);
    if (!previous && locations.size === 8) continue;
    const snippet = navigation.receipt.kind === 'proof' ? undefined : stderrSnippet(lines, index + 1, location);
    if (previous) {
      // One button represents all occurrences. Conflicting or partial evidence
      // must not turn a point into an arbitrary selection.
      if (previous.snippet?.text !== snippet?.text || previous.snippet?.width !== snippet?.width) delete previous.snippet;
      continue;
    }
    if (snippet) location.snippet = snippet;
    locations.set(label, location);
    const button = doc.createElement('button');
    button.type = 'button';
    button.className = 'stderr-location';
    button.dataset.focusKey = 'stderr-source-' + label;
    button.textContent = label;
    button.title = t(m('Reveal source line')) + ' · ' + label;
    button.setAttribute('aria-label', button.title);
    button.addEventListener('click', event => { event.stopPropagation(); navigation.navigate(location); });
    links.append(button);
  }
  return links.childElementCount ? links : null;
}

export function diagnosticRelatedList(
  doc: Document,
  diagnostic: Diagnostic,
  options: { currentPath?: string; workspaceRoot?: string; navigate?: (location: SourceLocation) => unknown } = {},
): HTMLElement | null {
  const items = diagnostic.relatedInformation;
  if (!Array.isArray(items) || !items.length) return null;
  const container = doc.createElement('div');
  container.className = 'diagnostic-related-list';
  const heading = doc.createElement('div');
  heading.className = 'diagnostic-related-heading';
  heading.textContent = t(m('Related locations'));
  container.append(heading);
  for (const related of items) {
    const item = doc.createElement('button');
    item.type = 'button';
    item.className = 'diagnostic-related-item';
    const message = doc.createElement('span');
    message.className = 'diagnostic-related-message';
    message.textContent = related.message;
    const location = doc.createElement('span');
    location.className = 'diagnostic-related-loc muted';
    location.textContent = formatRelatedLocation(
      related.location.uri,
      related.location.range,
      options.currentPath ?? '',
      options.workspaceRoot ?? '',
    );
    item.append(message, location);
    if (options.navigate) {
      const navigate = options.navigate;
      item.addEventListener('click', event => {
        event.stopPropagation();
        navigate(related.location);
      });
    }
    container.append(item);
  }
  return container;
}

export function renderDiagnosticTooltip(
  doc: Document,
  diagnostic: Diagnostic,
  options: {
    currentPath?: string;
    workspaceRoot?: string;
    navigate?: (location: SourceLocation) => unknown;
    explain?: (code: string) => unknown;
  } = {},
): HTMLElement {
  const container = doc.createElement('div');
  container.className = 'cm-verum-diagnostic';
  const header = doc.createElement('div');
  header.className = 'cm-verum-diagnostic-header';
  if (diagnostic.code != null) {
    if (options.explain) {
      header.append(diagnosticCodeButton(doc, diagnostic.code, options.explain));
    } else {
      const badge = doc.createElement('code');
      badge.className = 'diagnostic-code';
      badge.textContent = String(diagnostic.code);
      header.append(badge);
    }
  }
  const message = doc.createElement('span');
  message.className = 'cm-verum-diagnostic-message';
  message.textContent = diagnostic.message;
  header.append(message);
  container.append(header);
  const related = diagnosticRelatedList(doc, diagnostic, options);
  if (related) container.append(related);
  const context = diagnosticContext(doc, diagnostic);
  if (context) container.append(context);
  return container;
}

export function renderDiagnosticExplanation(doc: Document, explanation: DiagnosticExplanation): HTMLElement {
  const root = doc.createElement('div');
  root.className = 'diagnostic-explanation';
  if (explanation.not_found) {
    const empty = doc.createElement('p');
    empty.className = 'muted';
    empty.textContent = t(m('No explanation is available for diagnostic code {code}.', { code: explanation.code }));
    root.append(empty);
    return root;
  }
  if (explanation.source === 'registry' && explanation.category) {
    const meta = doc.createElement('p');
    meta.className = 'muted explanation-meta';
    meta.textContent = t(m('Registry summary · category: {category}', { category: explanation.category }));
    root.append(meta);
  }
  if (explanation.description.trim()) {
    const desc = doc.createElement('div');
    desc.className = 'explanation-description';
    for (const paragraph of explanation.description.split(/\n{2,}/)) {
      const text = paragraph.trim();
      if (!text) continue;
      const p = doc.createElement('p');
      p.textContent = text;
      desc.append(p);
    }
    root.append(desc);
  }
  if (explanation.examples.length) {
    const heading = doc.createElement('h3');
    heading.textContent = t(m('Examples'));
    root.append(heading);
    for (const example of explanation.examples) {
      const card = doc.createElement('section');
      card.className = 'explanation-example';
      const title = doc.createElement('p');
      title.className = 'explanation-example-title';
      title.textContent = example.description;
      card.append(title);
      const badLabel = doc.createElement('div');
      badLabel.className = 'explanation-code-label severity-1';
      badLabel.textContent = t(m('Incorrect'));
      const badPre = doc.createElement('pre');
      badPre.className = 'explanation-code';
      const badCode = doc.createElement('code');
      badCode.textContent = example.code;
      badPre.append(badCode);
      card.append(badLabel, badPre);
      if (example.correct) {
        const okLabel = doc.createElement('div');
        okLabel.className = 'explanation-code-label explanation-ok';
        okLabel.textContent = t(m('Correct'));
        const okPre = doc.createElement('pre');
        okPre.className = 'explanation-code';
        const okCode = doc.createElement('code');
        okCode.textContent = example.correct;
        okPre.append(okCode);
        card.append(okLabel, okPre);
      }
      root.append(card);
    }
  }
  if (explanation.solutions.length) {
    const heading = doc.createElement('h3');
    heading.textContent = t(m('Solutions'));
    root.append(heading);
    for (const solution of explanation.solutions) {
      const card = doc.createElement('section');
      card.className = 'explanation-solution';
      const title = doc.createElement('h4');
      title.textContent = solution.title;
      const body = doc.createElement('p');
      body.textContent = solution.description;
      card.append(title, body);
      if (solution.code) {
        const pre = doc.createElement('pre');
        pre.className = 'explanation-code';
        const code = doc.createElement('code');
        code.textContent = solution.code;
        pre.append(code);
        card.append(pre);
      }
      root.append(card);
    }
  }
  if (explanation.see_also.length) {
    const heading = doc.createElement('h3');
    heading.textContent = t(m('See also'));
    root.append(heading);
    const list = doc.createElement('ul');
    list.className = 'explanation-see-also';
    for (const entry of explanation.see_also) {
      const li = doc.createElement('li');
      li.textContent = entry;
      list.append(li);
    }
    root.append(list);
  }
  return root;
}

// The disclosure and the copied report use the same ordered compiler details.
export function diagnosticDetails(diagnostic: Diagnostic) {
  const evidence = diagnostic.data?.verum;
  const details: Array<{ title: ReturnType<typeof m>; lines: string[]; fixes?: SuggestedEdit[] }> = [];
  for (const [title, messages] of [[m('Context'), evidence?.notes], [m('Suggested action'), evidence?.help]] as const) {
    if (!Array.isArray(messages)) continue;
    const lines = messages.filter(message => typeof message === 'string' && message.trim());
    if (lines.length) details.push({ title, lines });
  }
  const fixes = evidence?.suggestedFixes;
  if (Array.isArray(fixes)) {
    const named = fixes.filter(fix => typeof fix?.message === 'string' && fix.message.trim());
    if (named.length) details.push({ title: m('Quick fix / Code actions'), lines: named.map(fix => fix.message), fixes: named });
  }
  return details;
}

export function diagnosticContext(doc: Document, diagnostic: Diagnostic,
  review?: (fix: SuggestedEdit) => HTMLButtonElement): HTMLElement | null {
  const details = diagnosticDetails(diagnostic);
  if (!details.length) return null;
  const context = doc.createElement('dl');
  context.className = 'diagnostic-context';
  fillDiagnosticContext(context, details, review);
  return context;
}

export function fillDiagnosticContext(context: HTMLElement, details: ReturnType<typeof diagnosticDetails>,
  review?: (fix: SuggestedEdit) => HTMLButtonElement) {
  const doc = context.ownerDocument;
  for (const { title, lines, fixes } of details) {
    const term = doc.createElement('dt'); setText(term, title); context.append(term);
    for (const [index, message] of lines.entries()) {
      const detail = doc.createElement('dd');
      const fix = fixes?.[index];
      if (review && fix && fix.uri == null && typeof fix.replacement === 'string' && fix.range) {
        detail.append(review(fix));
      } else {
        detail.textContent = message;
      }
      context.append(detail);
    }
  }
}
export type RecordMember = { name: string; selection_range: Range; annotation: { source: string; range: Range }; depends_on: number[] | null };
export type ArchitectureAnnotation = {
  attribute: { source: string; range: Range };
  supplied: Array<{ name: string | null; value: { source: string; range: Range } }>;
} & ({ state: 'declared'; canonical: Record<string, unknown> } | { state: 'invalid'; message: string });
export type Declaration = { id: string; name: string; kind: string; type_display?: string | null; record_fields?: RecordMember[]; range: Range; selection_range: Range; requirements: Array<{ source: string; range: Range }>; preconditions?: Array<{ source: string; range: Range }>; postconditions?: Array<{ source: string; range: Range }>; architecture?: ArchitectureAnnotation[] };
export type Binding = { name: string; type_display: string; source_module?: string; definition: { uri: string; range: Range } | null };
export type Mount = { source: string; range: Range; resolution?:
  | { state: 'resolved'; bindings: { start: number; end: number } }
  | { state: 'unresolved'; reason: string } | null };
export type DependencyDiagnostic = { uri: string; source_hash: string; diagnostic: Diagnostic };
export type ContextProvideSite = {
  context: string;
  alias?: string | null;
  enclosing: string;
  scoped: boolean;
  source: string;
  range: Range;
};
export type Analysis = { library_metadata?: { sha256: string; format_version: number } | null; project_revision?: string | null; bindings?: Binding[]; source_hash: string; version: number; parsed: boolean; analysis_scope: string; diagnostics: Diagnostic[]; dependency_diagnostics?: DependencyDiagnostic[]; declarations: Declaration[]; mounts: Mount[]; provides?: ContextProvideSite[]; architecture?: ArchitectureAnnotation[] | null };
export function analysisScopeLabel(scope: Analysis['analysis_scope']) {
  switch (scope) {
    case 'project-sources-with-library-metadata': return m('Project sources and compiled standard library');
    case 'project-sources-with-builtins': return m('Project sources and compiler builtins');
    case 'single-module-with-builtins': return m('Current module and compiler builtins');
    default: return m('Analysis scope unavailable');
  }
}
export type DocumentRevision = { path: string; source: string; source_mode?: SourceMode };
export type LanguageReply<T> = { source_hash: string; source_mode: SourceMode; version: number; result: T };
export const sameRevision = (left: DocumentRevision, right: DocumentRevision) => left.path === right.path && left.source === right.source && (left.source_mode ?? 'source') === (right.source_mode ?? 'source');

// One immutable source can serve thousands of hints, decorations and edits.
// Keep only the last index, so closing tabs cannot accumulate old buffers.
class SourcePositions {
  private readonly starts = [0];
  private readonly ends: number[] = [];
  readonly source: string;

  constructor(source: string) {
    this.source = source;
    for (let i = 0; i < source.length; ++i) {
      const unit = source.charCodeAt(i);
      if (unit !== 10 && unit !== 13) continue;
      this.ends.push(i);
      if (unit === 13 && source.charCodeAt(i + 1) === 10) i++;
      this.starts.push(i + 1);
    }
    this.ends.push(source.length);
  }

  // JavaScript and LSP count UTF-16 units. Only navigation may clamp.
  offset(line: number, character: number, clamp = false): number | null {
    if (!Number.isInteger(line) || !Number.isInteger(character) || line < 0 || character < 0 || line >= this.starts.length) return null;
    const at = this.starts[line] + character;
    if (at > this.ends[line]) return clamp ? this.ends[line] : null;
    const before = this.source.charCodeAt(at - 1), after = this.source.charCodeAt(at);
    if (before >= 0xd800 && before <= 0xdbff && after >= 0xdc00 && after <= 0xdfff) return null;
    return at;
  }

  position(offset: number): Position {
    const at = Math.min(this.source.length, Math.max(0, offset));
    let low = 0, high = this.ends.length - 1;
    while (low < high) {
      const mid = Math.floor((low + high) / 2);
      if (this.ends[mid] < at) low = mid + 1;
      else high = mid;
    }
    // A cursor between CR and LF denotes the start of the following line.
    return { line: low, character: Math.max(0, at - this.starts[low]) };
  }
}

let lastPositions: SourcePositions | undefined;
export function sourcePositions(source: string): SourcePositions {
  if (lastPositions?.source !== source) lastPositions = new SourcePositions(source);
  return lastPositions;
}
export function positionAt(source: string, offset: number): Position {
  return sourcePositions(source).position(offset);
}
export function offsetAt(source: string, position: Position): number | null {
  return sourcePositions(source).offset(position.line, position.character, true);
}
export function rangeOffsets(source: string, range: Range): { from: number; to: number } | null {
  const from = offsetAt(source, range.start), to = offsetAt(source, range.end);
  return from !== null && to !== null && from <= to ? { from, to } : null;
}
// Validate the complete edit set before changing a buffer. Invalid, overlapping
// or ambiguous edits must never partially apply or split a Unicode scalar.
export function textEditChanges(source: string, edits: unknown): Array<{ from: number; to: number; insert: string }> | null {
  if (edits === null) return [];
  if (!Array.isArray(edits)) return null;
  const changes = [];
  const positions = sourcePositions(source);
  const position = (value: unknown): value is Position => !!value && typeof value === 'object' && 'line' in value && 'character' in value;
  for (const edit of edits) {
    if (!edit || typeof edit.newText !== 'string' || !position(edit.range?.start) || !position(edit.range?.end)) return null;
    const { start, end } = edit.range;
    const from = positions.offset(start.line, start.character);
    const to = positions.offset(end.line, end.character);
    if (from === null || to === null || from > to) return null;
    changes.push({ from, to, insert: edit.newText });
  }
  changes.sort((left, right) => left.from - right.from || left.to - right.to);
  for (let i = 1; i < changes.length; i++) {
    if (changes[i].from < changes[i - 1].to || changes[i].from === changes[i - 1].from) return null;
  }
  return changes;
}
// The editor can commit one buffer atomically. Never flatten a workspace
// edit or discard other files, resource operations or required annotations.
export function documentEditChanges(revision: DocumentRevision, root: string, edit: unknown) {
  if (!edit || typeof edit !== 'object' || !('changes' in edit) ||
      'documentChanges' in edit || 'changeAnnotations' in edit) return null;
  const { changes } = edit;
  if (!changes || typeof changes !== 'object' || Array.isArray(changes)) return null;
  const entries = Object.entries(changes);
  if (entries.length !== 1) return null;
  const [uri, edits] = entries[0];
  if (!uri.startsWith('file://') || /[?#]/.test(uri) || workspaceFilePath(uri, root) !== revision.path ||
      !Array.isArray(edits) || edits.some(e => e && typeof e === 'object' && 'annotationId' in e)) return null;
  return textEditChanges(revision.source, edits);
}

export type WorkspaceFileEdits = {
  path: string;
  edits: Array<{ range: Range; newText: string }>;
};

/**
 * Validate a multi-file LSP `WorkspaceEdit` (`changes` map) against the
 * workspace root. Returns null if any URI escapes the workspace root, carries
 * query/fragment suffixes, uses unsupported resource operations, or contains
 * malformed TextEdit ranges.
 */
export function workspaceEditChanges(root: string, edit: unknown): WorkspaceFileEdits[] | null {
  if (!edit || typeof edit !== 'object' || !('changes' in edit) ||
      'documentChanges' in edit || 'changeAnnotations' in edit) return null;
  const { changes } = edit as { changes: unknown };
  if (!changes || typeof changes !== 'object' || Array.isArray(changes)) return null;
  const isPos = (value: unknown): value is Position =>
    !!value && typeof value === 'object'
    && typeof (value as { line?: unknown }).line === 'number'
    && typeof (value as { character?: unknown }).character === 'number';
  const out: WorkspaceFileEdits[] = [];
  for (const [uri, rawEdits] of Object.entries(changes)) {
    if (!uri.startsWith('file://') || /[?#]/.test(uri)) return null;
    const path = workspaceFilePath(uri, root);
    if (!path || !Array.isArray(rawEdits)) return null;
    const edits: Array<{ range: Range; newText: string }> = [];
    for (const item of rawEdits) {
      if (!item || typeof item !== 'object' || 'annotationId' in item) return null;
      const e = item as { range?: { start?: unknown; end?: unknown }; newText?: unknown };
      if (typeof e.newText !== 'string' || !e.range || !isPos(e.range.start) || !isPos(e.range.end)) return null;
      edits.push({ range: { start: e.range.start, end: e.range.end }, newText: e.newText });
    }
    out.push({ path, edits });
  }
  out.sort((a, b) => a.path.localeCompare(b.path));
  return out;
}

// Only a live, single-file code action can open the review. The stored
// suggestion identifies the edit the user chose; it is never applied directly.
export function currentSuggestedAction(revision: DocumentRevision, root: string,
  fix: SuggestedEdit, items: CodeActionItem[]): CodeActionItem | null {
  if (fix.uri != null) return null;
  const expected = textEditChanges(revision.source, [{ range: fix.range, newText: fix.replacement }])?.[0];
  if (!expected) return null;
  const matches = items.filter(item => {
    if (item?.title !== fix.message || item.kind !== 'quickfix' || item.disabled != null || item.command != null) return false;
    const edits = documentEditChanges(revision, root, item.edit);
    return edits?.length === 1 && edits[0].from === expected.from && edits[0].to === expected.to &&
      edits[0].insert === expected.insert;
  });
  return matches.length === 1 ? matches[0] : null;
}

// Use LSP coordinates directly. Treat a caret and a zero-width diagnostic
// as points, including a point at the beginning of a nonempty selection.
export function diagnosticsAt(diagnostics: Diagnostic[], selection: Range) {
  const compare = (a: Position, b: Position) => a.line - b.line || a.character - b.character;
  return diagnostics.filter(({ range }) => {
    if (compare(selection.start, selection.end) === 0) {
      return compare(range.start, selection.start) <= 0 && compare(selection.start, range.end) <= 0;
    }
    if (compare(range.start, range.end) === 0) {
      return compare(selection.start, range.start) <= 0 && compare(range.start, selection.end) < 0;
    }
    return compare(range.start, selection.end) < 0 && compare(selection.start, range.end) < 0;
  });
}

export async function librarySource(uri: string) {
  if (!isLibrarySource(uri)) throw new Error(t(m('Invalid standard library address.')));
  const { api } = await import('./api');
  const reply = await api<{ uri: string; text: string; languageId: string }>('language.source', { uri });
  if (reply?.uri !== uri || reply.languageId !== 'verum' || typeof reply.text !== 'string') {
    throw new Error(t(m('The language service returned a different standard library source.')));
  }
  return reply.text;
}

const TOP_LEVEL_METHODS = new Set([
  'textDocument/codeAction',
  'textDocument/references',
  'textDocument/rename',
  'textDocument/inlayHint',
  'verum/validateRefinement',
  'verum/inferRefinement',
  'verum/promoteToChecked',
  'callHierarchy/incomingCalls',
  'callHierarchy/outgoingCalls',
  'typeHierarchy/supertypes',
  'typeHierarchy/subtypes',
  'workspace/symbol',
]);
export async function languageRequest<T>(
  revision: DocumentRevision,
  method = 'analyze',
  argument?: Position | FormattingOptions | Record<string, unknown>,
) {
  const { api } = await import('./api');
  // The installed SDK owns the content. Never send a virtual buffer as a
  // mutable workspace overlay or pass its URI through a filesystem endpoint.
  const payload: Record<string, unknown> = isLibrarySource(revision.path)
    ? { path: revision.path, method } : { ...revision, method };
  if (argument) {
    if (method === 'textDocument/formatting') payload.options = argument;
    else if (TOP_LEVEL_METHODS.has(method)) Object.assign(payload, argument);
    else payload.position = argument;
  }
  const reply = await api<LanguageReply<T>>('language.request', payload);
  if (reply.source_mode !== (revision.source_mode ?? 'source')) throw new Error(t(m('Language analysis did not preserve the requested source mode.')));
  return reply;
}
