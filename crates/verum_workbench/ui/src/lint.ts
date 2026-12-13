import { diagnosticFilter, diagnosticLevels, diagnosticPosition, diagnosticText, findingReport } from './diagnostics.ts';
import { m, setText, t } from './i18n.ts';
import type { Position } from './language.ts';

export type LintFinding = {
  rule: string; severity: number; message: string; suggestion?: string; position: Position | null; edits: unknown[];
};
export type LintFile = { path: string; source_hash: string; parsed: boolean; findings: LintFinding[] };
export type LintReport = { schema_version: number; files: LintFile[] };

export function lintLevel(finding: LintFinding | null) {
  if (!finding) return 1;
  return diagnosticLevels[finding.severity - 1] ? finding.severity : 3;
}

export function lintMessage(finding: LintFinding | null) {
  return finding?.message ?? m('Source could not be parsed');
}

function lintSuggestion(finding: LintFinding | null) {
  if (typeof finding?.suggestion !== 'string') return '';
  const suggestion = finding.suggestion.trim();
  return suggestion && suggestion !== finding.message.trim() ? suggestion : '';
}

/** The suggestion describes the finding. Only concrete edits enable review. */
export function lintRow(entry: HTMLButtonElement, finding: LintFinding | null, index: number,
  review: () => HTMLButtonElement) {
  const doc = entry.ownerDocument;
  const row = doc.createElement('div');
  row.className = 'lint-row';
  row.append(entry);
  if (finding?.edits.length) row.append(review());
  const suggestion = lintSuggestion(finding);
  if (suggestion) {
    const details = doc.createElement('dl');
    details.className = 'diagnostic-context lint-suggestion';
    details.id = 'lint-suggestion-' + index;
    const label = doc.createElement('dt');
    setText(label, m('Suggested action'));
    const body = doc.createElement('dd');
    body.textContent = suggestion;
    details.append(label, body);
    entry.setAttribute('aria-describedby', details.id);
    row.append(details);
  }
  return row;
}

/** Count exactly the rows Studio can show, before filtering or pagination. */
export function lintPage(report: LintReport, query: string, limit: number, level = 0) {
  const filter = diagnosticFilter(query, level);
  const groups: { file: LintFile; findings: (LintFinding | null)[] }[] = [];
  let shown = 0, matched = 0, total = 0, parsed = 0;
  for (const file of report.files) {
    if (file.parsed) parsed++;
    const findings: (LintFinding | null)[] = [];
    const needsParseNotice = !file.parsed && !file.findings.some(finding => finding.rule === 'parse-error');
    for (const finding of needsParseNotice ? [null, ...file.findings] : file.findings) {
      total++;
      const location = finding?.position ? diagnosticPosition(finding.position, file.path) : file.path;
      const text = diagnosticText([location, finding?.rule ?? 'parse-error',
        t(lintMessage(finding)), lintSuggestion(finding)]);
      if (!filter.matches(text, lintLevel(finding))) continue;
      matched++;
      if (shown < limit) { findings.push(finding); shown++; }
    }
    if (findings.length) groups.push({ file, findings });
  }
  const summary = m('Shown {shown} · Matches {matched} · Total {total} · Files parsed {parsed}/{files}',
    { shown, matched, total, parsed, files: report.files.length });
  const empty = !total ? m('No findings in saved sources') : !matched ? m('No matching findings') : null;
  return { groups, total, matched, parsed, shown, count: filter.count(matched, total), summary, empty };
}

/** Traverse only the groups included in this rendering, including synthetic parse notices. */
export function lintReports(page: ReturnType<typeof lintPage>, root: string) {
  return page.groups.flatMap(({ file, findings }) => findings.map(finding => {
    const advice = lintSuggestion(finding);
    return findingReport(file.path, root, {
      label: m(diagnosticLevels[lintLevel(finding) - 1]), code: finding?.rule ?? 'parse-error',
      position: finding?.position ?? null, message: lintMessage(finding),
      details: advice ? [{ title: m('Suggested action'), lines: [advice] }] : [],
    });
  }));
}

/** Coverage belongs to the saved report. Filters and page changes leave it intact. */
export function lintCoverage(details: HTMLDetailsElement, report: LintReport | null,
  link: (file: LintFile) => HTMLButtonElement) {
  details.ontoggle = null;
  details.open = false;
  details.replaceChildren();
  const files = report?.files.filter(file => !file.parsed) ?? [];
  details.hidden = !files.length;
  if (!files.length) return;
  const summary = document.createElement('summary');
  setText(summary, m('Files that could not be parsed ({count})', { count: files.length }));
  details.append(summary);
  details.ontoggle = () => {
    if (!details.open) return;
    details.ontoggle = null;
    for (const file of files) details.append(link(file));
  };
}
