import { m, setAttribute, setText, t } from './i18n.ts';
import { renderHoverContent } from './hover-content.ts';
import { sourcePositions, type DocumentRevision, type Position, type Range, type SourceLocation } from './language.ts';
import { libraryPath } from './library-source.ts';
import { workspaceFilePath } from './project-tree.ts';

export type DefinitionResult = SourceLocation | SourceLocation[] | {
  targetUri: string; targetSelectionRange: Range; targetRange: Range;
}[] | null;

export function definitionPath(uri: string, root: string) {
  return libraryPath(uri) ? uri : workspaceFilePath(uri, root);
}

/** LSP LocationLink points at a declaration and separately at its name. */
export function definitionTargets(reply: DefinitionResult) {
  const seen = new Set<string>(), locations: SourceLocation[] = [];
  const valid = (p: Position) => Number.isSafeInteger(p?.line) && p.line >= 0 && Number.isSafeInteger(p.character) && p.character >= 0;
  for (const item of Array.isArray(reply) ? reply : reply ? [reply] : []) {
    if (!item || typeof item !== 'object') continue;
    const { uri, range } = 'targetUri' in item ? { uri: item.targetUri, range: item.targetSelectionRange } : item;
    if (!uri || typeof uri !== 'string' || !valid(range?.start) || !valid(range?.end)) continue;
    const { start, end } = range;
    if (end.line < start.line || (start.line === end.line && end.character < start.character)) continue;
    const key = JSON.stringify([uri, start.line, start.character, end.line, end.character]);
    if (!seen.has(key)) { seen.add(key); locations.push({ uri, range }); }
  }
  return locations;
}

/** Do not silently clamp invalid or stale declaration coordinates. */
export function definitionSpan(source: string, { start, end }: Range) {
  const index = sourcePositions(source);
  const from = index.offset(start.line, start.character), to = index.offset(end.line, end.character);
  if (from === null || to === null || to < from) throw new Error(t(m('The source changed. Request the definition again.')));
  return { from, to };
}

function excerpt(doc: Document, source: string, range: Range) {
  const { from, to } = definitionSpan(source, range);
  const index = sourcePositions(source);
  const code = doc.createElement('pre');
  code.className = 'definition-excerpt'; code.tabIndex = 0;
  setAttribute(code, 'aria-label', m('Definition preview'));
  // Limit rendering even when an LSP server returns a whole function as
  // the target. Line/column values and marks are UTF-16, like CodeMirror.
  for (let n = Math.max(0, range.start.line - 3); n <= range.start.line + 7; ++n) {
    const start = index.offset(n, 0);
    if (start === null) break;
    const end = index.offset(n, Number.MAX_SAFE_INTEGER, true)!;
    const row = doc.createElement('span'), line = doc.createElement('span');
    line.textContent = String(n + 1); line.setAttribute('aria-hidden', 'true');
    row.append(line);
    if (n === range.start.line) row.className = 'definition-current';
    if (from < end && to > start) {
      const mark = doc.createElement('mark');
      const first = Math.max(from, start), last = Math.min(to, end);
      mark.textContent = source.slice(first, last);
      row.append(source.slice(start, first), mark, source.slice(last, end));
    } else row.append(source.slice(start, end));
    code.append(row);
  }
  return code;
}

type Preview = {
  root: string;
  read: (path: string) => Promise<DocumentRevision>;
  documentation: (revision: DocumentRevision, position: Position) => Promise<unknown>;
  open: (location: SourceLocation, revision: DocumentRevision) => void;
};

export function definitionPeek(doc: Document, locations: SourceLocation[], hooks: Preview) {
  const panel = doc.createElement('div'), list = doc.createElement('div');
  const content = doc.createElement('div'), status = doc.createElement('div'), open = doc.createElement('button');
  panel.className = 'definition-peek'; list.className = 'definition-choices';
  list.setAttribute('role', 'group'); setAttribute(list, 'aria-label', m('Definitions'));
  status.className = 'definition-path'; status.setAttribute('role', 'status');
  content.className = 'definition-content';
  open.className = 'button primary'; open.type = 'button'; setText(open, m('Open definition'));
  let generation = 0, selected = -1, loaded: DocumentRevision | undefined;
  const choices = locations.map(({ uri, range }, i) => {
    const item = doc.createElement('button');
    const path = libraryPath(uri) ?? workspaceFilePath(uri, hooks.root) ?? uri;
    item.textContent = `${path}:${range.start.line + 1}:${range.start.character + 1}`;
    item.type = 'button'; item.title = uri;
    item.addEventListener('click', () => { if (i !== selected) void select(i); });
    item.addEventListener('keydown', event => {
      if (event.isComposing || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
      const last = choices.length - 1;
      const next = event.key === 'Home' ? 0 : event.key === 'End' ? last
        : event.key === 'ArrowDown' ? Math.min(i + 1, last) : event.key === 'ArrowUp' ? Math.max(i - 1, 0) : null;
      if (next !== null) {
        event.preventDefault();
        if (i !== next) { void select(next); choices[next].focus(); }
      } else if (event.key === 'Enter') { event.preventDefault(); if (selected === i) open.click(); }
    });
    return item;
  });
  open.addEventListener('click', () => { if (loaded) hooks.open(locations[selected], loaded); });
  async function select(i: number) {
    const ticket = ++generation;
    loaded = undefined; selected = i; open.disabled = true;
    choices.forEach((choice, index) => {
      choice.tabIndex = i === index ? 0 : -1;
      choice.setAttribute('aria-pressed', String(i === index));
    });
    const { uri, range } = locations[i], path = definitionPath(uri, hooks.root);
    setText(status, m('Loading definition…')); content.replaceChildren();
    try {
      if (!path) throw new Error(t(m('Definition is outside this workspace.')));
      const revision = await hooks.read(path);
      if (ticket !== generation) return;
      if (revision.path !== path) throw new Error(t(m('The source changed. Request the definition again.')));
      content.append(excerpt(doc, revision.source, range));
      loaded = revision; open.disabled = false;
      status.textContent = choices[i].textContent;
      // Documentation is optional. A slow or unavailable hover must not
      // prevent opening a valid location or replace the next selection.
      const contents = await hooks.documentation(revision, range.start);
      if (ticket !== generation) return;
      const docs = renderHoverContent(contents, doc);
      if (docs) content.append(docs);
    } catch (error) {
      if (ticket === generation && !loaded) status.textContent = error instanceof Error ? error.message : String(error);
    }
  }
  if (choices.length > 1) {
    choices[0].autofocus = true;
    list.append(...choices); panel.append(list);
  }
  panel.append(status, content, open);
  void select(0);
  return { panel, dispose() { ++generation; loaded = undefined; panel.remove(); } };
}
