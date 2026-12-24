import { m, setAttribute, setText, t, type Content } from './i18n.ts';
import { diagnosticDetails, fillDiagnosticContext, formatRelatedLocation, type Diagnostic, type Position, type SuggestedEdit } from './language.ts';
import { workspaceFilePath } from './project-tree.ts';

export const diagnosticLevels = ['Error', 'Warning', 'Information', 'Hint'] as const;
const normalize = (text: string) => text.replaceAll('\\', '/').toLowerCase();

// Keep a quoted phrase inside one field, even when a code or note happens
// to end with the word just before the start of the next field.
export function diagnosticText(fields: (string | number | undefined)[]) {
  return normalize(fields.join('\n'));
}

export function diagnosticFilter(query: string, level: number) {
  // An open quote groups the rest of the input while the user is typing.
  const terms = normalize(query).split('"')
    .flatMap((part, index) => index % 2 ? part.trim() : part.split(/\s+/))
    .filter(Boolean);
  return {
    matches: (text: string, severity: number) =>
      (!level || severity === level) && terms.every(term => text.includes(term)),
    count: (matched: number, total: number) =>
      total && (terms.length || level) ? matched + '/' + total : String(total),
  };
}

// Keep each finding, its expanded compiler context and its related links together.
// Index once per analysis; filtering must not rebuild buttons or reorder findings.
export function diagnosticRow(element: HTMLElement, entry: HTMLButtonElement, diagnostic: Diagnostic,
  path: string, local: boolean, workspaceRoot = '') {
  const details = diagnosticDetails(diagnostic);
  const terms = [diagnosticPosition(diagnostic.range.start, path), diagnostic.code, diagnostic.message, diagnostic.source,
    ...details.flatMap(detail => detail.lines),
    // Keep URI searches, but also match the decoded location displayed on the link.
    ...(diagnostic.relatedInformation ?? []).flatMap(({ message, location }) =>
      [message, location.uri, formatRelatedLocation(location.uri, location.range, path, workspaceRoot)])];
  // The editor treats missing severity as information.
  const severity = diagnostic.severity ?? 3;
  const level = diagnosticLevels[severity - 1] ? severity : 3;
  return { element, entry, diagnostic, path, local, details, text: diagnosticText(terms), level, label: m(diagnosticLevels[level - 1]) };
}

type Row = ReturnType<typeof diagnosticRow>;

// Keep a stable aria-controls target while collapsed. Only a checked user
// action needs the DOM for compiler messages and suggested edits.
export function diagnosticDisclosure(row: Row, review?: (fix: SuggestedEdit) => HTMLButtonElement) {
  if (!row.details.length) return null;
  const context = row.element.ownerDocument.createElement('dl');
  context.className = 'diagnostic-context';
  context.hidden = true;
  return {
    context,
    toggle() {
      if (!context.hasChildNodes()) fillDiagnosticContext(context, row.details, review);
      context.hidden = !context.hidden;
      return !context.hidden;
    },
  };
}

// Navigation may use the original URI. A clipboard location must instead be
// relative to the workspace or disclose only its line and column.
function reportPath(path: string, root: string): string {
  const relative = (workspaceFilePath(path, root) ?? path).replaceAll('\\', '/');
  if (!relative || /[:\u0000-\u001f\u007f]|%(?:2f|5c|00)/i.test(relative) ||
      relative.split('/').some(part => !part || part === '.' || part === '..')) {
    return t(m('File path unavailable'));
  }
  return relative;
}

// Use the same one-based location for navigation labels, search and copied reports.
export function diagnosticPosition(position: Position, path?: string) {
  const coordinates = String(position.line + 1) + ':' + String(position.character + 1);
  return path ? path + ':' + coordinates : coordinates;
}

// Serialize only this finding's compiler fields. Do not copy DOM text, editor
// contents, source hashes, navigation URIs or arbitrary diagnostic data.
export function diagnosticReport(row: Row, root: string): string {
  const { diagnostic, path, label } = row;
  return findingReport(path, root, {
    label, code: diagnostic.code, position: diagnostic.range.start, message: diagnostic.message,
    details: row.details, relatedInformation: diagnostic.relatedInformation,
  });
}

export function findingReport(path: string, root: string, finding: {
  label: Content; code?: string | number; position: Position | null; message: Content;
  details: ReturnType<typeof diagnosticDetails>; relatedInformation?: Diagnostic['relatedInformation'];
}) {
  const owner = reportPath(path, root);
  const title = t(finding.label) + (finding.code == null ? '' : ' ' + finding.code);
  const location = finding.position ? diagnosticPosition(finding.position, owner) : owner;
  const lines = [title + ' · ' + location, t(finding.message)];
  for (const detail of finding.details) {
    lines.push('', t(detail.title), ...detail.lines.map(line => '• ' + line));
  }
  if (finding.relatedInformation?.length) {
    lines.push('', t(m('Related locations')));
    for (const { location, message } of finding.relatedInformation) {
      const file = location.uri ? reportPath(location.uri, root) : owner;
      lines.push('• ' + diagnosticPosition(location.range.start, file) + ' · ' + message);
    }
  }
  // Compiler messages may themselves quote local file URIs.
  return lines.join('\n').replace(/\bfile:\/[^\s<>"']+/gi, uri => reportPath(uri, root));
}

type ReportActions = {
  iconButton: (name: 'copy', label: Content, action: () => Promise<void>) => HTMLButtonElement;
  notice: (message: Content) => void;
  announce: (message: Content) => void;
};

function reportButton(actions: ReportActions, label: Content,
    report: () => { text: string; success: Content } | undefined) {
  const copy = actions.iconButton('copy', label, async () => {
    if (copy.getAttribute('aria-busy') === 'true') return;
    const selected = report();
    if (!selected) {
      actions.notice(m('Diagnostics changed. Select a current finding.'));
      return;
    }
    copy.setAttribute('aria-busy', 'true');
    try {
      await navigator.clipboard.writeText(selected.text);
      actions.announce(selected.success);
    } catch {
      // Even reading navigator.clipboard can fail in a restricted browser.
      actions.notice(m('Could not copy the diagnostic. Check clipboard access in your browser.'));
    } finally {
      copy.removeAttribute('aria-busy');
    }
  });
  return copy;
}

export function diagnosticCopyButton(row: Row, root: string, actions: ReportActions & { current: () => boolean }) {
  const copy = reportButton(actions, m('Copy diagnostic'), () => actions.current()
    ? { text: diagnosticReport(row, root), success: m('Diagnostic copied') } : undefined);
  setAttribute(copy, 'aria-label', m('Copy diagnostic for {message}', { message: row.diagnostic.message }));
  return copy;
}

type Changed = (count: string, editorDiagnostics: Diagnostic[]) => void;

export function diagnosticFilterControls(controls: HTMLElement, changed: () => void) {
  const query = controls.querySelector<HTMLInputElement>('input')!;
  const severity = controls.querySelector<HTMLSelectElement>('select')!;
  const reset = controls.querySelector<HTMLButtonElement>('button')!;

  function refresh() {
    reset.disabled = !query.value && !severity.value;
    changed();
  }
  function clear() {
    query.value = '';
    severity.options[0].selected = true;
    refresh();
  }
  query.addEventListener('input', refresh);
  severity.addEventListener('change', refresh);
  reset.addEventListener('click', () => { clear(); query.focus(); });
  controls.addEventListener('keydown', event => {
    if (event.key !== 'Escape' || event.defaultPrevented || event.isComposing || reset.disabled ||
        event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
    event.preventDefault();
    event.stopPropagation();
    clear();
    query.focus();
  });
  return { query, severity, clear };
}

// Each scope publishes only its rendered selection. Format it on demand so
// the clipboard uses the current locale and never reads text from the DOM.
export function visibleDiagnosticActions(controls: HTMLElement, id: string, actions: ReportActions) {
  type Selection = { entries: readonly HTMLButtonElement[]; current: () => boolean; reports: () => string[] };
  let selected: Selection | undefined;
  const query = controls.querySelector<HTMLInputElement>('input')!;
  const hint = m('Match words in any order. Use double quotes for an exact phrase. Enter opens the first visible finding. Shift+Enter opens the last.');
  setAttribute(query, 'title', hint);
  setAttribute(query, 'aria-description', hint);
  query.setAttribute('aria-keyshortcuts', 'Enter Shift+Enter');
  query.addEventListener('keydown', event => {
    if (event.key !== 'Enter' || event.defaultPrevented || event.isComposing || event.repeat ||
        event.altKey || event.ctrlKey || event.metaKey || query.disabled || !query.isConnected ||
        query.closest('[hidden], [inert]') || !selected?.current()) return;
    // Use the same checked navigation as a click, including source revisions
    // and unsaved draft prompts. Never pick a related link or a quick fix.
    const entry = selected.entries.at(event.shiftKey ? -1 : 0);
    if (!entry?.isConnected || entry.disabled || entry.closest('[hidden], [inert]')) return;
    event.preventDefault();
    event.stopPropagation();
    entry.click();
  });

  const copy = reportButton(actions, m('Copy visible diagnostics'), () => {
    if (copy.disabled || !copy.isConnected || copy.closest('[hidden], [inert]')) return undefined;
    if (!selected?.current()) return undefined;
    const rows = selected.reports();
    if (!rows.length) return undefined;
    return { text: rows.join('\n\n'), success: m('Diagnostics copied ({count})', { count: rows.length }) };
  });
  copy.id = id;
  copy.disabled = true;
  controls.append(copy);

  function update() { copy.disabled = Boolean(controls.hidden) || !selected; }
  return {
    show(entries: readonly HTMLButtonElement[], current: () => boolean, reports: () => string[]) {
      selected = entries.length ? { entries, current, reports } : undefined;
      update();
    },
    clear() { selected = undefined; update(); },
    setActive(active: boolean) { controls.hidden = !active; update(); },
  };
}

export function moduleDiagnosticFilters(controls: HTMLElement, status: HTMLElement, actions: ReportActions) {
  const { query, severity, clear } = diagnosticFilterControls(controls, refresh);
  const selection = visibleDiagnosticActions(controls, 'diagnostic-copy-visible', actions);
  let snapshot: { rows: Row[]; root: string; current: () => boolean; changed: Changed } | undefined;

  function refresh() {
    if (!snapshot?.current()) return;
    const { rows, root, current, changed } = snapshot;
    const filter = diagnosticFilter(query.value, Number(severity.value));
    const local: Diagnostic[] = [];
    const visible: Row[] = [];
    for (const row of rows) {
      const hidden = !filter.matches(row.text, row.level);
      if (row.element.hidden !== hidden) row.element.hidden = hidden;
      if (!hidden) visible.push(row);
      // The existing F8 commands navigate CodeMirror's current document only.
      // In project lint mode, the hidden module filters must not limit navigation.
      if (row.local && (!hidden || controls.hidden)) local.push(row.diagnostic);
    }
    const total = rows.length;
    selection.show(visible.map(row => row.entry), current, () => visible.map(row => diagnosticReport(row, root)));
    status.hidden = false;
    status.classList.toggle('sr-only', visible.length !== 0);
    setText(status, total === 0 ? m('No module diagnostics') : visible.length === 0 ? m('No matching findings')
      : total === 1 ? m('1 diagnostic') : m('{shown} of {total} diagnostics', { shown: visible.length, total }));
    changed(filter.count(visible.length, total), local);
  }

  return {
    show(rows: Row[], root: string, current: () => boolean, changed: Changed) {
      selection.clear();
      snapshot = { rows, root, current, changed };
      refresh();
    },
    setProjectScope(project: boolean) {
      if (controls.hidden === project) return;
      selection.setActive(!project);
      refresh();
    },
    invalidate(resetFilters = false) {
      snapshot = undefined;
      selection.clear();
      status.hidden = true;
      status.textContent = '';
      if (resetFilters) clear();
    },
  };
}
