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

type Site = Omit<Operation, 'offset'>;
type Entry = Site & { count: number };

function compareReports(previous: Report, current: Report) {
  // Offsets are local to a build. Count repeated calls without guessing
  // which occurrence moved or disappeared when the offsets changed.
  const sites = new Map<string, Site & { previous: number; current: number }>();
  for (const [side, report] of [['previous', previous], ['current', current]] as const) {
    for (const [module, rows] of report.rows) {
      for (const { function: fn, operation } of rows) {
        const key = JSON.stringify([module, fn, operation]);
        const site = sites.get(key) ?? { module, function: fn, operation, previous: 0, current: 0 };
        site[side]++;
        sites.set(key, site);
      }
    }
  }
  const added: Entry[] = [], removed: Entry[] = [], remaining: Entry[] = [];
  for (const { previous: before, current: after, ...site } of sites.values()) {
    const common = Math.min(before, after);
    if (common) remaining.push({ ...site, count: common });
    if (after > before) added.push({ ...site, count: after - before });
    if (before > after) removed.push({ ...site, count: before - after });
  }
  return { added, removed, remaining };
}

function showComparison(listing: HTMLElement, previous: Report, current: Report) {
  const { added, removed, remaining } = compareReports(previous, current);
  const total = element('p', m('Affected modules: {before} → {after}. Reported sites: {old} → {now}.', {
    before: previous.rows.size, after: current.rows.size, old: previous.count, now: current.count,
  }));
  listing.append(total);
  function group(title: Content, entries: Entry[]) {
    const caption = m('{title} · Sites: {sites} · Modules: {modules}', {
      title, sites: entries.reduce((sum, row) => sum + row.count, 0),
      modules: new Set(entries.map(row => row.module)).size,
    });
    if (!entries.length) { listing.append(element('div', caption)); return; }
    const details = element('details');
    details.append(element('summary', caption));
    for (const row of entries) {
      const item = element('p');
      item.append(element('code', row.module), element('br'), element('code', row.function),
        element('br'), element('code', row.operation), ' ', element('span', m('×{count}', { count: row.count })));
      details.append(item);
    }
    listing.append(details);
  }
  group(m('Added'), added);
  group(m('No longer listed'), removed);
  group(m('Still listed'), remaining);
  listing.append(element('p', m('Counts use the module, function and operation, ignoring byte offsets. These reports alone cannot establish language readiness.')));
}

// Each file picker has its own revision. Invalidate its contribution before
// awaiting I/O, including on read errors and explicit removal.
function bindPicker(input: HTMLInputElement, status: HTMLElement, update: (report?: Report) => void, clear?: HTMLButtonElement) {
  let request = 0;
  async function select(file?: File) {
    const sequence = ++request;
    update();
    if (!file) {
      clear?.remove();
      setText(status, m('No report selected.'));
      return;
    }
    if (clear) input.after(clear);
    setText(status, m('Reading report…'));
    const result = await readReport(file);
    if (sequence !== request) return;
    if (typeof result === 'string') { setText(status, messages[result]); return; }
    setText(status, result.count ? m('Affected modules: {modules}. Unavailable operations: {operations}.', {
      modules: result.rows.size, operations: result.count,
    }) : m('The producer listed no unavailable operations for this build.'));
    update(result);
  }
  input.addEventListener('change', () => select(input.files?.[0]));
  clear?.addEventListener('click', () => {
    input.value = '';
    select();
    input.focus();
  });
}

export function stdlibReportSection() {
  const section = element('section'), heading = element('h3', m('Standard library report'));
  section.className = 'settings-section stdlib-report';
  heading.id = 'stdlib-report-title';
  section.setAttribute('aria-labelledby', heading.id);
  const fields = element('dl');
  const help = element('p', m('Choose a build log or the JSON from [stdlib-unavailable]. The file stays in this browser. The report describes that build only.'));
  help.id = 'stdlib-report-help';

  function picker(id: string, label: Content) {
    const name = element('label', label), input = element('input');
    name.id = id + '-label';
    name.setAttribute('for', id);
    input.type = 'file';
    input.id = id;
    const term = element('dt'), value = element('dd'), status = element('div', m('No report selected.'));
    status.id = id + '-status';
    status.setAttribute('role', 'status');
    status.setAttribute('aria-labelledby', name.id);
    status.setAttribute('aria-atomic', 'true');
    input.setAttribute('aria-describedby', status.id);
    term.append(name);
    value.append(input, status);
    fields.append(term, value);
    return { input, status };
  }

  const current = picker('stdlib-report-file', m('Local file'));
  current.input.after(help);
  current.input.setAttribute('aria-describedby', help.id);
  const previous = picker('stdlib-report-previous', m('Previous report (optional)'));
  const clear = element('button', m('Remove previous report'));
  clear.type = 'button';
  clear.className = 'button';

  const changes = element('dt', m('Comparison')), comparison = element('dd');
  changes.id = 'stdlib-report-changes';
  comparison.id = 'stdlib-report-comparison';
  comparison.setAttribute('aria-labelledby', changes.id);
  const operations = element('dt', m('Current operations')), listing = element('dd');
  operations.hidden = listing.hidden = changes.hidden = comparison.hidden = true;
  fields.append(changes, comparison, operations, listing);
  section.append(heading, fields);

  let before: Report | undefined, after: Report | undefined;
  function compare() {
    comparison.replaceChildren();
    changes.hidden = comparison.hidden = !before || !after;
    if (before && after) showComparison(comparison, before, after);
  }
  bindPicker(current.input, current.status, report => {
    after = report;
    listing.replaceChildren();
    operations.hidden = listing.hidden = !report?.count;
    if (report?.count) showOperations(listing, report);
    compare();
  });
  bindPicker(previous.input, previous.status, report => {
    before = report;
    compare();
  }, clear);
  return section;
}
