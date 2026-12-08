export type DiffLine = {
  kind: 'context' | 'add' | 'remove';
  oldLine: number | null;
  newLine: number | null;
  text: string;
};

export type DiffStats = {
  added: number;
  removed: number;
  lines: DiffLine[];
  truncated: boolean;
};

const MAX_LCS_LINES = 600;
const MAX_RENDER_LINES = 800;

/**
 * Compute a bounded line-level diff between `before` and `after`.
 * Falls back to a simple prefix/suffix split when files exceed MAX_LCS_LINES
 * so huge files never stall the UI thread.
 */
export function computeLineDiff(before: string, after: string): DiffStats {
  const oldLines = before === '' ? [] : before.replace(/\r\n/g, '\n').split('\n');
  const newLines = after === '' ? [] : after.replace(/\r\n/g, '\n').split('\n');

  // Trim identical prefix & suffix before DP to stay fast even on large files.
  let prefix = 0;
  const minLen = Math.min(oldLines.length, newLines.length);
  while (prefix < minLen && oldLines[prefix] === newLines[prefix]) prefix++;

  let suffix = 0;
  while (
    suffix < minLen - prefix &&
    oldLines[oldLines.length - 1 - suffix] === newLines[newLines.length - 1 - suffix]
  ) {
    suffix++;
  }

  const midOld = oldLines.slice(prefix, oldLines.length - suffix);
  const midNew = newLines.slice(prefix, newLines.length - suffix);

  const raw: DiffLine[] = [];
  for (let i = 0; i < prefix; i++) {
    raw.push({ kind: 'context', oldLine: i + 1, newLine: i + 1, text: oldLines[i] });
  }

  let added = 0;
  let removed = 0;

  if (midOld.length <= MAX_LCS_LINES && midNew.length <= MAX_LCS_LINES) {
    const m = midOld.length;
    const n = midNew.length;
    const dp = new Uint32Array((m + 1) * (n + 1));
    const stride = n + 1;
    for (let i = m - 1; i >= 0; i--) {
      for (let j = n - 1; j >= 0; j--) {
        if (midOld[i] === midNew[j]) {
          dp[i * stride + j] = dp[(i + 1) * stride + (j + 1)] + 1;
        } else {
          const down = dp[(i + 1) * stride + j];
          const right = dp[i * stride + (j + 1)];
          dp[i * stride + j] = down >= right ? down : right;
        }
      }
    }
    let i = 0;
    let j = 0;
    while (i < m && j < n) {
      if (midOld[i] === midNew[j]) {
        raw.push({ kind: 'context', oldLine: prefix + i + 1, newLine: prefix + j + 1, text: midOld[i] });
        i++; j++;
      } else if (dp[(i + 1) * stride + j] >= dp[i * stride + (j + 1)]) {
        raw.push({ kind: 'remove', oldLine: prefix + i + 1, newLine: null, text: midOld[i] });
        removed++; i++;
      } else {
        raw.push({ kind: 'add', oldLine: null, newLine: prefix + j + 1, text: midNew[j] });
        added++; j++;
      }
    }
    while (i < m) {
      raw.push({ kind: 'remove', oldLine: prefix + i + 1, newLine: null, text: midOld[i] });
      removed++; i++;
    }
    while (j < n) {
      raw.push({ kind: 'add', oldLine: null, newLine: prefix + j + 1, text: midNew[j] });
      added++; j++;
    }
  } else {
    for (let i = 0; i < midOld.length; i++) {
      raw.push({ kind: 'remove', oldLine: prefix + i + 1, newLine: null, text: midOld[i] });
      removed++;
    }
    for (let j = 0; j < midNew.length; j++) {
      raw.push({ kind: 'add', oldLine: null, newLine: prefix + j + 1, text: midNew[j] });
      added++;
    }
  }

  for (let k = 0; k < suffix; k++) {
    const oi = oldLines.length - suffix + k;
    const ni = newLines.length - suffix + k;
    raw.push({ kind: 'context', oldLine: oi + 1, newLine: ni + 1, text: oldLines[oi] });
  }

  // Collapse long unchanged spans to 3 lines of context around each change.
  const keep = new Uint8Array(raw.length);
  for (let i = 0; i < raw.length; i++) {
    if (raw[i].kind !== 'context') {
      const lo = Math.max(0, i - 3);
      const hi = Math.min(raw.length - 1, i + 3);
      for (let k = lo; k <= hi; k++) keep[k] = 1;
    }
  }
  const filtered: DiffLine[] = [];
  for (let i = 0; i < raw.length; i++) {
    if (keep[i]) filtered.push(raw[i]);
  }
  const truncated = filtered.length > MAX_RENDER_LINES;
  return {
    added,
    removed,
    lines: truncated ? filtered.slice(0, MAX_RENDER_LINES) : filtered,
    truncated,
  };
}

/** Safe DOM renderer for unified line diffs (strictly textContent, zero innerHTML). */
export function renderUnifiedDiff(diff: DiffStats, document: Document): HTMLElement {
  const container = document.createElement('div');
  container.className = 'unified-diff';
  if (diff.lines.length === 0) {
    const empty = document.createElement('p');
    empty.className = 'muted';
    empty.textContent = 'No textual line changes.';
    container.append(empty);
    return container;
  }
  const table = document.createElement('div');
  table.className = 'unified-diff-lines';
  for (const line of diff.lines) {
    const row = document.createElement('div');
    row.className = `diff-row diff-${line.kind}`;
    const num = document.createElement('span');
    num.className = 'diff-gutter';
    num.textContent = `${line.oldLine ?? ''} ${line.newLine ?? ''}`.trim();
    const sigil = document.createElement('span');
    sigil.className = 'diff-sigil';
    sigil.textContent = line.kind === 'add' ? '+' : line.kind === 'remove' ? '−' : ' ';
    const code = document.createElement('span');
    code.className = 'diff-text';
    code.textContent = line.text;
    row.append(num, sigil, code);
    table.append(row);
  }
  container.append(table);
  return container;
}
