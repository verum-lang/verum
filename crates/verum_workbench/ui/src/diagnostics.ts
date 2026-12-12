import { m, setText } from './i18n.ts';
import type { Diagnostic } from './language.ts';

const levels = ['Error', 'Warning', 'Information', 'Hint'] as const;
const normalize = (text: string) => text.replaceAll('\\', '/').toLowerCase();

// Keep each finding, its expanded compiler context and its related links together.
// Index once per analysis; filtering must not rebuild buttons or reorder findings.
export function diagnosticRow(element: HTMLElement, diagnostic: Diagnostic, path: string, local: boolean) {
  const details = diagnostic.data?.verum;
  const terms = [path, diagnostic.code, diagnostic.message, diagnostic.source,
    ...[details?.notes, details?.help].flatMap(lines => Array.isArray(lines) ? lines : []),
    ...(diagnostic.relatedInformation ?? []).flatMap(info => [info.message, info.location.uri])];
  // The editor treats missing severity as information.
  const severity = diagnostic.severity ?? 3;
  const level = levels[severity - 1] ? severity : 3;
  return { element, diagnostic, local, text: normalize(terms.join(' ')), level, label: m(levels[level - 1]) };
}

type Row = ReturnType<typeof diagnosticRow>;
type Changed = (count: string, editorDiagnostics: Diagnostic[]) => void;

export function moduleDiagnosticFilters(controls: HTMLElement, status: HTMLElement) {
  const query = controls.querySelector<HTMLInputElement>('input')!;
  const severity = controls.querySelector<HTMLSelectElement>('select')!;
  const reset = controls.querySelector<HTMLButtonElement>('button')!;
  let snapshot: { rows: Row[]; current: () => boolean; changed: Changed } | undefined;

  function refresh() {
    reset.disabled = !query.value && !severity.value;
    if (!snapshot?.current()) return;
    const { rows, changed } = snapshot;
    const terms = normalize(query.value.trim()).split(/\s+/).filter(Boolean);
    const level = Number(severity.value);
    const local: Diagnostic[] = [];
    let visible = 0;
    for (const row of rows) {
      const hidden = (level !== 0 && level !== row.level) || !terms.every(term => row.text.includes(term));
      if (row.element.hidden !== hidden) row.element.hidden = hidden;
      if (!hidden) visible++;
      // The existing F8 commands navigate CodeMirror's current document only.
      // In project lint mode, the hidden module filters must not limit navigation.
      if (row.local && (!hidden || controls.hidden)) local.push(row.diagnostic);
    }
    const total = rows.length;
    status.hidden = false;
    status.classList.toggle('sr-only', visible !== 0);
    setText(status, total === 0 ? m('No module diagnostics') : visible === 0 ? m('No matching findings')
      : m('{shown} of {total} diagnostics', { shown: visible, total }));
    changed(total && (terms.length || severity.value) ? visible + '/' + total : String(total), local);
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
  return {
    show(rows: Row[], current: () => boolean, changed: Changed) {
      snapshot = { rows, current, changed };
      refresh();
    },
    setProjectScope(project: boolean) {
      if (controls.hidden === project) return;
      controls.hidden = project;
      refresh();
    },
    invalidate(resetFilters = false) {
      snapshot = undefined;
      status.hidden = true;
      status.textContent = '';
      if (resetFilters) clear();
    },
  };
}
