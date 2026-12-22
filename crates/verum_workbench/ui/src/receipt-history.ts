import { m, setAttribute, setText, t } from './i18n.ts';
import { operationLabel } from './execution-view.ts';
import { icon } from './icons.ts';
import { receiptHistorySignature, type Receipt } from './model.ts';

const normalize = (text: string) => text.normalize('NFC').toLowerCase();
const needsAttention = new Set<Receipt['status']>(['failed', 'exhausted', 'inconclusive', 'unsupported']);

/** An event arriving after the host took a snapshot requires another read.
 * A live event stream has no periodic poll to repair a missed terminal state.
 * Coalesce bursts into a single successor, also when the first request fails. */
export function historyRefresh(read: () => Promise<void>) {
  let tail = Promise.resolve();
  let queued: Promise<void> | null = null;
  function start() {
    queued = null;
    return read();
  }
  return () => {
    if (!queued) queued = tail = tail.then(start, start);
    return queued;
  };
}

/** Newest first. Do not index arbitrary stdout, source, or proof payloads. */
export function visibleReceipts(receipts: readonly Receipt[], path: string, scope: string, query: string): Receipt[] {
  const words = normalize(query).split(/\s+/u).filter(Boolean);
  return receipts.filter(r => {
    if (scope === 'file' && (r.kind === 'test' || r.path !== path)) return false;
    if (scope === 'running' && r.status !== 'running') return false;
    if (scope === 'attention' && !needsAttention.has(r.status)) return false;
    if (scope === 'proof' && r.kind !== 'proof') return false;
    if (scope === 'agent' && !r.agent) return false;
    if (!words.length) return true;
    const labels = normalize([r.id, r.path, r.kind, r.status, r.declaration, r.test_filter, r.source_hash,
      r.proof_profile, r.agent?.conversation, r.agent?.connection, r.agent?.turn, r.agent?.review_id,
      t(operationLabel(r.kind)), t(m(r.status))].join(' '));
    return words.every(word => labels.includes(word));
  }).reverse();
}

function label(className: string) {
  const span = document.createElement('span');
  span.className = className;
  return span;
}

function row(receipt: Receipt, choose: (id: string) => void) {
  const button = document.createElement('button');
  button.type = 'button';
  button.className = 'history-item';
  const { id, kind } = receipt;
  button.dataset.focusKey = id;
  button.addEventListener('click', () => choose(id));
  const heading = label('history-row'), operation = label('history-kind');
  setText(operation, operationLabel(kind));
  const status = label('badge'), path = label('history-path'), target = label('history-target'), time = label('history-time');
  heading.append(icon(kind === 'proof' ? 'proof' : kind === 'check' ? 'check' : 'run'), operation, status);
  button.append(heading, target, path, time);
  return {
    button,
    update(r: Receipt, elapsed: number) {
      status.className = 'badge ' + r.status;
      setText(status, m(r.status));
      const name = r.declaration || r.test_filter;
      target.hidden = !name && !r.agent;
      setText(target, name || (r.agent ? m('Agent · {name}', {name: r.agent.conversation}) : ''));
      setText(path, r.path);
      setText(time, m('{seconds}s · {hash}', {seconds: Math.max(0, elapsed / 1000), hash: r.source_hash.slice(0, 7)}));
      setAttribute(button, 'title', m('{kind} · {path} · {status}', {
        kind: operationLabel(kind), path: name ? r.path + ' · ' + name : r.path, status: m(r.status),
      }));
    },
    signature: '',
  };
}

/** Reuse the button itself during polling. Selection and the running clock
 * should not destroy focus, scroll position or an active pointer gesture. */
export function historyRows(container: HTMLElement, choose: (id: string) => void) {
  const rows = new Map<string, ReturnType<typeof row>>();
  container.addEventListener('keydown', event => {
    if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
    const item = event.target as HTMLElement;
    const next = event.key === 'ArrowDown' ? item.nextElementSibling : event.key === 'ArrowUp' ? item.previousElementSibling
      : event.key === 'Home' ? container.firstElementChild : event.key === 'End' ? container.lastElementChild : null;
    if (next instanceof HTMLButtonElement) { event.preventDefault(); next.focus(); }
  });
  return (visible: Receipt[], selected: string | null, elapsed: (receipt: Receipt) => number) => {
    const keep = new Set(visible.map(r => r.id));
    for (const [id, entry] of rows) if (!keep.has(id)) {
      entry.button.remove();
      rows.delete(id);
    }
    let cursor = container.firstElementChild;
    for (const receipt of visible) {
      let entry = rows.get(receipt.id);
      if (!entry) {
        entry = row(receipt, choose);
        rows.set(receipt.id, entry);
      }
      const ms = elapsed(receipt);
      const stamp = receiptHistorySignature([receipt], null, () => Math.floor(ms / 1000));
      if (entry.signature !== stamp) {
        entry.update(receipt, ms);
        entry.signature = stamp;
      }
      const active = String(selected === receipt.id);
      if (entry.button.getAttribute('aria-current') !== active) entry.button.setAttribute('aria-current', active);
      if (cursor !== entry.button) container.insertBefore(entry.button, cursor);
      cursor = entry.button.nextElementSibling;
    }
  };
}
