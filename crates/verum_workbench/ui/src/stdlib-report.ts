import { m, setText, type Content } from './i18n.ts';

type Operation = { module: string; function: string; operation: string; offset: number };
type Report = { rows: Map<string, Operation[]>; count: number };
type Problem = 'missing' | 'multiple' | 'invalid' | 'mismatch' | 'oversize' | 'unreadable';
const marker = '[stdlib-unavailable]';
const maxBytes = 32 * 1024 * 1024;
const maxRows = 4096;

function record(value: unknown, keys: string[]): value is Record<string, unknown> {
  return typeof value === 'object' && value !== null && !Array.isArray(value)
    && Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key));
}

function label(value: unknown): value is string {
  return typeof value === 'string' && value.length > 0 && value.length <= 4096 && value === value.trim()
    && !/[\u0000-\u001f\u007f-\u009f\u202a-\u202e\u2066-\u2069]/u.test(value);
}

// JSON.parse silently keeps only the last duplicate key. The schema has two
// root members and exactly four scalar members per operation. Count the raw
// member separators outside strings too, including escaped spellings of keys.
function memberCount(json: string) {
  let quoted = false, count = 0;
  for (let i = 0; i < json.length; i++) {
    if (quoted && json[i] === '\\') i++;
    else if (json[i] === '"') quoted = !quoted;
    else if (!quoted && json[i] === ':') count++;
  }
  return count;
}

export function parseStdlibReport(text: string): Report | Problem {
  const lines = text.matchAll(/^[ \t]*\[stdlib-unavailable[^\r\n]*/gm);
  const first = lines.next().value?.[0].trimStart();
  if (!lines.next().done) return 'multiple';
  if (first && !first.startsWith(marker)) return 'invalid';
  const json = first ? first.slice(marker.length).trim() : text.trim();
  if (!first && !json.startsWith('{')) return 'missing';
  let value: unknown;
  try { value = JSON.parse(json); } catch { return 'invalid'; }
  if (!record(value, ['affected_modules', 'operations']) || !Array.isArray(value.operations)
    || !Number.isSafeInteger(value.affected_modules) || Number(value.affected_modules) < 0) return 'invalid';
  if (value.operations.length > maxRows) return 'oversize';
  if (memberCount(json) !== 2 + value.operations.length * 4) return 'invalid';

  const rows = new Map<string, Operation[]>(), seen = new Set<string>();
  for (const item of value.operations) {
    if (!record(item, ['module', 'function', 'operation', 'offset'])) return 'invalid';
    const { module, function: fn, operation, offset } = item;
    if (!label(module) || !label(fn) || !label(operation) || !/^@[a-zA-Z_]\w*(?:\(.+\))?$/.test(operation)
      || typeof offset !== 'number' || !Number.isInteger(offset) || offset < 0 || offset > 0xffffffff) return 'invalid';
    const site = JSON.stringify([module, fn, offset]);
    if (seen.has(site)) return 'invalid';
    seen.add(site);
    const group = rows.get(module) ?? [];
    group.push({ module, function: fn, operation, offset });
    rows.set(module, group);
  }
  if (rows.size !== value.affected_modules) return 'mismatch';
  return { rows, count: seen.size };
}

async function readReport(file: File): Promise<Report | Problem> {
  if (file.size > maxBytes) return 'oversize';
  let bytes: ArrayBuffer;
  try { bytes = await file.arrayBuffer(); } catch { return 'unreadable'; }
  if (bytes.byteLength !== file.size) return 'unreadable';
  try { return parseStdlibReport(new TextDecoder('utf-8', { fatal: true }).decode(bytes)); }
  catch { return 'invalid'; }
}

function element<K extends keyof HTMLElementTagNameMap>(tag: K, text?: Content) {
  const node = document.createElement(tag);
  if (text !== undefined) setText(node, text);
  return node;
}

const messages = {
  missing: m('No [stdlib-unavailable] report was found. The number of affected modules is unknown.'),
  multiple: m('The log contains multiple reports. Select one build or its JSON report.'),
  invalid: m('Invalid standard library report. Check the encoding, fields and duplicate entries.'),
  mismatch: m('The reported module count disagrees with the list of operations.'),
  oversize: m('Choose a file up to {size} MiB with up to {count} operations.', { size: maxBytes / 1024 / 1024, count: maxRows }),
  unreadable: m('Could not read the selected file. Select it again.'),
} as const;

// Scope the filter and its state to a single validated, non-empty report.
function showOperations(listing: HTMLElement, report: Report) {
  const label = element('label', m('Filter by module, function or operation'));
  const search = element('input'), clear = element('button', m('Clear filter'));
  search.type = 'search';
  search.id = 'stdlib-report-filter';
  search.autocomplete = 'off';
  search.spellcheck = false;
  label.setAttribute('for', search.id);
  clear.type = 'button';
  clear.className = 'button';
  const controls = element('div'), count = element('p');
  controls.className = 'button-row stdlib-report-filter';
  controls.append(search, clear);
  count.id = 'stdlib-report-matches';
  count.setAttribute('role', 'status');
  count.setAttribute('aria-atomic', 'true');
  search.setAttribute('aria-describedby', count.id);
  listing.append(label, controls, count);

  const groups = Array.from(report.rows, ([owner, rows]) => {
    const group = element('details'), summary = element('summary');
    group.append(summary);
    const entries = rows.map(row => {
      const item = element('p');
      item.append(element('code', row.operation), element('br'), element('code', row.function),
        element('br'), element('span', m('Byte offset {offset}', { offset: row.offset })));
      group.append(item);
      return { item, fn: row.function.toLowerCase(), operation: row.operation.toLowerCase() };
    });
    listing.append(group);
    return { group, summary, owner, module: owner.toLowerCase(), entries, wasOpen: false };
  });

  let filtering = false;
  function filter() {
    const query = search.value.trim().toLowerCase();
    let shown = 0;
    for (const row of groups) {
      const wholeModule = row.module.includes(query);
      let matches = 0;
      for (const { item, fn, operation } of row.entries) {
        item.hidden = !(wholeModule || fn.includes(query) || operation.includes(query));
        if (!item.hidden) matches++;
      }
      row.group.hidden = !matches;
      row.summary.textContent = row.owner + ' (' + matches + ')';
      // Reveal hits while searching, restore the reader's place on reset.
      if (query && !filtering) row.wasOpen = row.group.open;
      if (query || filtering) row.group.open = query ? matches > 0 : row.wasOpen;
      shown += matches;
    }
    filtering = !!query;
    clear.disabled = !search.value;
    setText(count, shown ? m('Showing {shown} of {total}.', { shown, total: report.count })
      : m('No matching operations (0 of {total}).', { total: report.count }));
  }
  search.addEventListener('input', filter);
  clear.addEventListener('click', () => {
    search.value = '';
    filter();
    search.focus();
  });
  filter();
}

export function stdlibReportSection() {
  const section = element('section'), heading = element('h3', m('Standard library report'));
  section.className = 'settings-section';
  heading.id = 'stdlib-report-title';
  section.setAttribute('aria-labelledby', heading.id);
  const fields = element('dl'), input = element('input'), name = element('label', m('Local file'));
  input.type = 'file';
  input.id = 'stdlib-report-file';
  name.setAttribute('for', input.id);
  const help = element('p', m('Choose a build log or the JSON from [stdlib-unavailable]. The file stays in this browser. The report describes that build only.'));
  help.id = 'stdlib-report-help';
  input.setAttribute('aria-describedby', help.id);
  const fileLabel = element('dt'), file = element('dd');
  fileLabel.append(name);
  file.append(input, help);
  const status = element('dd', m('No report selected.'));
  status.setAttribute('role', 'status');
  status.setAttribute('aria-atomic', 'true');
  const operations = element('dt', m('Operations')), listing = element('dd');
  operations.hidden = listing.hidden = true;
  fields.append(fileLabel, file, element('dt', m('Status')), status, operations, listing);
  section.append(heading, fields);

  let request = 0;
  input.addEventListener('change', async () => {
    const sequence = ++request, selected = input.files?.[0];
    operations.hidden = listing.hidden = true;
    listing.replaceChildren();
    if (!selected) { setText(status, m('No report selected.')); return; }
    setText(status, m('Reading report…'));
    const result = await readReport(selected);
    if (sequence !== request) return;
    if (typeof result === 'string') { setText(status, messages[result]); return; }
    if (!result.count) { setText(status, m('The producer listed no unavailable operations for this build.')); return; }
    setText(status, m('Affected modules: {modules}. Unavailable operations: {operations}.', {
      modules: result.rows.size, operations: result.count,
    }));
    showOperations(listing, result);
    operations.hidden = listing.hidden = false;
  });
  return section;
}
