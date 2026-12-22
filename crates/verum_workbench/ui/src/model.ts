import type { RuntimeReport } from './runtime';
export type RunPermissions = 'source' | 'deny-all' | 'allow-all';
export type SourceMode = 'source' | 'script';
export type ProofProfile = 'verum-source-pi-id/1' | 'verum-source-finite/1';
type AgentTurn = { connection: string; conversation: string; turn: string };
export type AgentReview = AgentTurn & { review_id: string };
export type TestCaseOutcome = {
  name: string;
  status: string;
  duration_ms?: number | null;
  message?: string | null;
};
export type TestRunSummary = {
  passed: number;
  failed: number;
  skipped: number;
  total: number;
  cases?: TestCaseOutcome[];
};
export type ExecutionPlan = {
  source_mode?: SourceMode | null;
  kind: 'run' | 'check' | 'proof' | 'test'; path: string; source_hash: string;
  executable: string; timeout_ms: number; permissions: RunPermissions | null; runtime_diagnostics?: boolean | null; declaration: string | null;
  proof_profile?: ProofProfile | null;
  check_requires?: boolean | null;
  test_filter?: string | null;
};
export type Receipt = {
  agent?: (AgentTurn & { review_id?: string | null }) | null;
  source_mode?: SourceMode | null;
  id: string; kind: 'run' | 'check' | 'proof' | 'test'; path: string; source_hash: string;
  status: 'running' | 'succeeded' | 'failed' | 'cancelled' | 'exhausted' | 'inconclusive' | 'unsupported';
  stdout: string; stderr: string; exit_code: number | null; elapsed_ms: number; proof?: unknown;
  saved_requires?: boolean;
  input_diagnostic?: unknown;
  test_summary?: TestRunSummary | null;
  timeout_ms?: number; evidence_path?: string; version?: number; check_snapshot?: string;
  started_unix_ms?: number; termination?: string;
  runtime_diagnostics?: boolean | null; runtime?: RuntimeReport | null; runtime_error?: string | null;
  permissions?: RunPermissions | null; declaration?: string | null;
  proof_profile?: ProofProfile | null;
  check_requires?: boolean | null;
  test_filter?: string | null;
};

export const STARTER = '#!/usr/bin/env verum\nlet answer = 6 * 7;\nprint(answer);\n';
export const IDENTITY = 'theorem identity(A: Type, x: A): A proof = x;\n';

export type DocumentRevision = { path: string; editVersion: number };
export function sameDocumentRevision(left: DocumentRevision, right: DocumentRevision): boolean {
  return left.path === right.path && left.editVersion === right.editVersion;
}

// Consent and fetched content belong to the editor revision that requested them.
// Keep typing enabled, but never replace a draft changed across an async boundary.
export async function replaceDocumentRevision<T>(revision: DocumentRevision,
  current: () => DocumentRevision, prepare: () => Promise<T | null>, apply: (value: T) => void,
): Promise<'applied' | 'cancelled' | 'stale'> {
  const expected = { ...revision };
  if (!sameDocumentRevision(expected, current())) return 'stale';
  const value = await prepare();
  if (value === null) return 'cancelled';
  if (!sameDocumentRevision(expected, current())) return 'stale';
  apply(value);
  return 'applied';
}

export function isStale(receipt: Receipt, path: string, hash: string | null, sourceMode: SourceMode = 'source'): boolean {
  return receipt.path !== path || hash === null || receipt.source_hash !== hash || receipt.source_mode !== sourceMode;
}

const receiptLimit = 128;

export function mergeReceipts(existing: Receipt[], changes: Receipt[], removed: readonly string[] = []): Receipt[] {
  const records = new Map(existing.map(receipt => [receipt.id, receipt]));
  for (const receipt of changes) {
    const previous = records.get(receipt.id);
    if (previous?.version !== undefined && receipt.version !== undefined && previous.version > receipt.version) continue;
    records.set(receipt.id, receipt);
  }
  // Only the host knows which jobs it evicted. A job may have completed and
  // disappeared between polls, or been skipped because its record was locked.
  for (const id of removed) records.delete(id);
  const ordered = [...records.values()].sort((left, right) => (left.started_unix_ms ?? 0) - (right.started_unix_ms ?? 0));
  // A single operation.read can arrive ahead of the next list. Mirror the
  // host's terminal-first eviction so slow jobs remain reachable for cancel.
  let excess = ordered.length - receiptLimit;
  if (excess <= 0) return ordered;
  return ordered.filter(receipt => {
    if (excess <= 0 || receipt.status === 'running') return true;
    excess--;
    return false;
  });
}

export function knownReceiptVersions(receipts: Receipt[]): Record<string, number> | null {
  if (!receipts.length || receipts.some(receipt => receipt.version === undefined)) return null;
  return Object.fromEntries(receipts.map(receipt => [receipt.id, receipt.version!]));
}

export function receiptHistorySignature(
  receipts: Receipt[],
  selectedReceipt: string | null,
  elapsedSeconds: (receipt: Receipt) => number,
): string {
  const entries = receipts.map(receipt => {
    const versionKey = receipt.version !== undefined ? `v${receipt.version}` : `${receipt.kind}:${receipt.path}:${receipt.status}`;
    const timeKey = receipt.status === 'running' ? elapsedSeconds(receipt) : receipt.elapsed_ms;
    return `${receipt.id}@${versionKey}:${timeKey}`;
  });
  return `${selectedReceipt ?? ''}|${entries.join(',')}`;
}

export function receiptDetailSignature(
  receipt: Receipt,
  currentPath: string,
  currentHash: string | null,
  mode: SourceMode,
  elapsedSeconds: number,
): string {
  const versionKey = receipt.version !== undefined
    ? `v${receipt.version}`
    : `${receipt.status}:${receipt.stdout.length}:${receipt.stderr.length}:${receipt.exit_code ?? ''}:${receipt.termination ?? ''}`;
  const timeKey = receipt.status === 'running' ? elapsedSeconds : receipt.elapsed_ms;
  return `${receipt.id}@${versionKey}|${currentPath}|${currentHash ?? ''}|${mode}|${timeKey}`;
}

export function reviewedOperationId(value: unknown, review: AgentReview): string | null {
  const receipt = value as Partial<Receipt> | null;
  const agent = receipt?.agent;
  if (!agent?.review_id || typeof receipt?.id !== 'string' || !receipt.id) return null;
  return agent.review_id === review.review_id && agent.connection === review.connection
    && agent.conversation === review.conversation && agent.turn === review.turn ? receipt.id : null;
}

export function safeAuthUrl(value: unknown): string | null {
  if (typeof value !== 'string') return null;
  try { const url = new URL(value); return url.protocol === 'https:' && !url.username && !url.password ? url.href : null; }
  catch { return null; }
}

export function relativeVerumPath(value: string): string | null {
  const path = value.trim();
  if (!path.endsWith('.vr') || path.startsWith('/') || path.includes('\\') || /[\u0000-\u001f]/.test(path)) return null;
  if (path.split('/').some(part => !part || part.startsWith('.'))) return null;
  return path;
}

export type ReviewKind = 'source' | 'execution' | 'read' | 'handoff' | 'unsupported';
export function approvalKind(method: string, hostKind: unknown): ReviewKind {
  if (method === 'item/tool/call' && (hostKind === 'source' || hostKind === 'read' || hostKind === 'execution' || hostKind === 'handoff')) return hostKind;
  return 'unsupported';
}

export function approvalReply(method: string, approved: boolean, gateOverride = false): Record<string, unknown> {
  if (method === 'item/tool/call') {
    return approved && gateOverride ? { approved, gateOverride: true } : { approved };
  }
  return { decision: approved ? 'accept' : 'decline' };
}

export function parseArguments(value: unknown): Record<string, unknown> {
  if (typeof value === 'string') { try { return parseArguments(JSON.parse(value)); } catch { return {}; } }
  return value && typeof value === 'object' && !Array.isArray(value) ? value as Record<string, unknown> : {};
}
