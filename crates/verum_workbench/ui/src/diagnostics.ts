import { m, setAttribute, setText, t, type Content } from './i18n.ts';
import { diagnosticDetails, type Diagnostic, type Range } from './language.ts';
import { workspaceFilePath } from './project-tree.ts';

export const diagnosticLevels = ['Error', 'Warning', 'Information', 'Hint'] as const;
export const diagnosticText = (text: string) => text.replaceAll('\\', '/').toLowerCase();

export function diagnosticFilter(query: string, level: number) {
  const terms = diagnosticText(query.trim()).split(/\s+/).filter(Boolean);
  return {
    matches: (text: string, severity: number) =>
      (!level || severity === level) && terms.every(term => text.includes(term)),
    count: (matched: number, total: number) =>
      total && (terms.length || level) ? matched + '/' + total : String(total),
  };
}

// Keep each finding, its expanded compiler context and its related links together.
// Index once per analysis; filtering must not rebuild buttons or reorder findings.
export function diagnosticRow(element: HTMLElement, diagnostic: Diagnostic, path: string, local: boolean) {
  const terms = [path, diagnostic.code, diagnostic.message, diagnostic.source,
    ...diagnosticDetails(diagnostic).flatMap(detail => detail.lines),
    ...(diagnostic.relatedInformation ?? []).flatMap(info => [info.message, info.location.uri])];
  // The editor treats missing severity as information.
  const severity = diagnostic.severity ?? 3;
  const level = diagnosticLevels[severity - 1] ? severity : 3;
  return { element, diagnostic, path, local, text: diagnosticText(terms.join(' ')), level, label: m(diagnosticLevels[level - 1]) };
}

type Row = ReturnType<typeof diagnosticRow>;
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

function position(range: Range) {
  return String(range.start.line + 1) + ':' + String(range.start.character + 1);
}

// Serialize only this finding's compiler fields. Do not copy DOM text, editor
// contents, source hashes, navigation URIs or arbitrary diagnostic data.
export function diagnosticReport(row: Row, root: string): string {
  const { diagnostic, path, label } = row;
  const owner = reportPath(path, root);
  const title = diagnostic.code == null ? t(label) : t(label) + ' ' + diagnostic.code;
  const lines = [title + ' · ' + owner + ':' + position(diagnostic.range), diagnostic.message];
  for (const detail of diagnosticDetails(diagnostic)) {
    lines.push('', t(detail.title), ...detail.lines.map(line => '• ' + line));
  }
  if (diagnostic.relatedInformation?.length) {
    lines.push('', t(m('Related locations')));
    for (const { location, message } of diagnostic.relatedInformation) {
      const file = location.uri ? reportPath(location.uri, root) : owner;
      lines.push('• ' + file + ':' + position(location.range) + ' · ' + message);
    }
  }
  // Compiler messages may themselves quote local file URIs.
  return lines.join('\n').replace(/\bfile:\/[^\s<>"']+/gi, uri => reportPath(uri, root));
}

type CopyActions = {
  iconButton: (name: 'copy', label: Content, action: () => Promise<void>) => HTMLButtonElement;
  current: () => boolean;
  notice: (message: Content) => void;
  announce: (message: Content) => void;
};

function reportButton(actions: Omit<CopyActions, 'current'>, label: Content,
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

export function diagnosticCopyButton(row: Row, root: string, actions: CopyActions) {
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

export function moduleDiagnosticFilters(controls: HTMLElement, status: HTMLElement,
    actions: Omit<CopyActions, 'current'>) {
  const { query, severity, clear } = diagnosticFilterControls(controls, refresh);
  let snapshot: { rows: Row[]; root: string; current: () => boolean; changed: Changed } | undefined;
  const visible: Row[] = [];
  const copy = reportButton(actions, m('Copy visible diagnostics'), () => {
    if (!snapshot?.current() || controls.hidden || !visible.length) return undefined;
    const { root } = snapshot;
    return {
      text: visible.map(row => diagnosticReport(row, root)).join('\n\n'),
      success: m('Diagnostics copied ({count})', { count: visible.length }),
    };
  });
  copy.id = 'diagnostic-copy-visible';
  copy.disabled = true;
  controls.append(copy);

  function refresh() {
    if (!snapshot?.current()) return;
    const { rows, changed } = snapshot;
    const filter = diagnosticFilter(query.value, Number(severity.value));
    const local: Diagnostic[] = [];
    visible.length = 0;
    for (const row of rows) {
      const hidden = !filter.matches(row.text, row.level);
      if (row.element.hidden !== hidden) row.element.hidden = hidden;
      if (!hidden) visible.push(row);
      // The existing F8 commands navigate CodeMirror's current document only.
      // In project lint mode, the hidden module filters must not limit navigation.
      if (row.local && (!hidden || controls.hidden)) local.push(row.diagnostic);
    }
    const total = rows.length;
    copy.disabled = controls.hidden || !visible.length;
    status.hidden = false;
    status.classList.toggle('sr-only', visible.length !== 0);
    setText(status, total === 0 ? m('No module diagnostics') : visible.length === 0 ? m('No matching findings')
      : m('{shown} of {total} diagnostics', { shown: visible.length, total }));
    changed(filter.count(visible.length, total), local);
  }

  return {
    show(rows: Row[], root: string, current: () => boolean, changed: Changed) {
      visible.length = 0;
      copy.disabled = true;
      snapshot = { rows, root, current, changed };
      refresh();
    },
    setProjectScope(project: boolean) {
      if (controls.hidden === project) return;
      controls.hidden = project;
      refresh();
    },
    invalidate(resetFilters = false) {
      snapshot = undefined;
      visible.length = 0;
      copy.disabled = true;
      status.hidden = true;
      status.textContent = '';
      if (resetFilters) clear();
    },
  };
}
