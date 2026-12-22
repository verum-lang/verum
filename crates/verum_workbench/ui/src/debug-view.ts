/**
 * Pure models & edit builders for Studio S3 (Interactive VBC Debugger) and
 * Studio S4 (CBGR Escape-Analysis Heatmap & Live Proof Infoview).
 *
 * 100% solver-agnostic: third-party SMT backend names never appear anywhere.
 */

export type BreakpointInfo = {
  line: number;
  actual_line: number;
  verified: boolean;
  pc: number | null;
};

export type StackFrameInfo = {
  id: number;
  name: string;
  line: number | null;
  column: number | null;
  pc: number;
  is_current: boolean;
};

export type CbgrRefMeta = {
  tier: number;
  kind: string;
  generation?: number | null;
  epoch?: number | null;
  capabilities?: string | null;
  valid?: boolean | null;
  mutable?: boolean | null;
};

export type VariableInfo = {
  name: string;
  value: string;
  ty: string;
  is_parameter: boolean;
  register: number;
  cbgr?: CbgrRefMeta | null;
};

export type CbgrRuntimeCounters = {
  tier0_refs: number;
  tier1_refs: number;
  tier2_refs: number;
  cbgr_checks: number;
  cbgr_violations: number;
};

export type DebugSnapshot = {
  status: 'idle' | 'stopped' | 'terminated' | 'error';
  stop_reason: string | null;
  path: string | null;
  line: number | null;
  column: number | null;
  pc: number | null;
  instructions_executed: number;
  return_value: string | null;
  error: string | null;
  frames: StackFrameInfo[];
  variables: VariableInfo[];
  selected_frame: number;
  cbgr: CbgrRuntimeCounters;
  breakpoints: BreakpointInfo[];
  stdout?: string;
  stderr?: string;
};

export type CbgrRefEntry = {
  line: number;
  column: number;
  end_line: number;
  end_column: number;
  from_offset: number;
  to_offset: number;
  sigil: string;
  mutable: boolean;
  tier: number;
  tier_label: string;
  deref_cost_ns: number;
  promotable: boolean;
  reason: string;
  replacement: string | null;
  function: string;
};

export type CbgrHeatmapSummary = {
  total_refs: number;
  tier0_count: number;
  tier1_count: number;
  tier2_count: number;
  promotable_count: number;
  estimated_saved_ns: number;
};

export type CbgrHeatmapReport = {
  parsed: boolean;
  refs: CbgrRefEntry[];
  summary: CbgrHeatmapSummary;
};

export type ProofObligation = {
  kind: string;
  line: number;
  text: string;
};

export type ProofGateFinding = {
  code: string;
  severity: 'block' | 'warn';
  symbol: string;
  message: string;
  detail: string;
};

export type RefinementSite = {
  line: number;
  character: number;
  label: string;
};

export type TacticSuggestionView = {
  snippet: string;
  rationale: string;
  score: number;
  category: string;
};

export type CursorGoalView = {
  hypotheses: string[];
  goal: string;
  suggested_tactics?: TacticSuggestionView[];
};

export type TacticTryStep = {
  tactic: string;
  status: 'accepted' | 'rejected' | 'undone' | 'redone' | 'noop' | 'error';
  message: string;
  remaining_goals: number;
  complete: boolean;
};

export type TacticTryReport = {
  theorem: string;
  parsed: boolean;
  complete: boolean;
  remaining_goals: number;
  focused_goal?: string | null;
  steps: TacticTryStep[];
  proof_tree_dot?: string | null;
  suggested_next?: TacticSuggestionView[];
};

export type TheoremDependency = {
  name: string;
  kind: string;
};

export type RefinementTraceStep = {
  line: number;
  operation: string;
  value: string;
  explanation: string;
};

export type RefinementCounterexample = {
  variable: string;
  value: string;
  type?: string;
  constraint: string;
  violation_reason: string;
  trace?: RefinementTraceStep[];
};

export type RefinementDiagnosticView = {
  message: string;
  counterexample?: RefinementCounterexample | null;
};

export type ValidateRefinementReply = {
  status?: string;
  valid?: boolean;
  diagnostics?: RefinementDiagnosticView[];
  performance_ms?: number;
};

export type ProofItemView = {
  name: string;
  kind: string;
  line: number;
  end_line: number;
  active: boolean;
  verify_mode: string;
  proof_mode: string | null;
  obligations: ProofObligation[];
  honesty_status: 'sound' | 'warn' | 'blocked';
  findings: ProofGateFinding[];
  proof_profile: 'verum-source-pi-id/1' | 'verum-source-finite/1' | null;
  verification_status?: 'verified' | 'rejected' | 'saved' | 'vacuous' | 'inconclusive' | 'unchecked' | 'running';
  verification_receipt?: string;
  refinement_sites?: RefinementSite[];
  cursor_goal?: CursorGoalView | null;
  dependencies?: TheoremDependency[];
  uses_axiom?: boolean;
  transitive_axioms?: string[];
  has_unproved_dep?: boolean;
};

export function selectRefinementPosition(item: ProofItemView): { line: number; character: number } {
  const site = item.refinement_sites?.[0];
  if (site) {
    return { line: Math.max(0, site.line - 1), character: Math.max(0, site.character) };
  }
  return { line: Math.max(0, item.line - 1), character: 0 };
}

export type ProofInfoviewSummary = {
  theorems: number;
  axioms: number;
  contract_fns: number;
  total_obligations: number;
  honesty_blocks: number;
  honesty_warnings: number;
};

export type ProofInfoviewReport = {
  parsed: boolean;
  cursor_line: number | null;
  items: ProofItemView[];
  summary: ProofInfoviewSummary;
};

export type CbgrGutterBadge = {
  line: number;
  tier: number;
  promotable: boolean;
  title: string;
};

/**
 * Convert a byte-offset range into UTF-16 code unit offsets for CodeMirror 6.
 */
export function byteOffsetToUtf16(source: string, byteOffset: number): number {
  if (byteOffset <= 0) return 0;
  const encoder = new TextEncoder();
  let bytes = 0;
  let i = 0;
  while (i < source.length && bytes < byteOffset) {
    const code = source.codePointAt(i)!;
    const step = code > 0xffff ? 2 : 1;
    bytes += encoder.encode(source.slice(i, i + step)).length;
    i += step;
  }
  return i;
}

/**
 * Build non-overlapping CodeMirror edits for promoting one or more Tier-0 CBGR
 * references to `&checked` / `&checked mut`. Validates that each span still
 * begins with `&` in `source` so stale reports never corrupt the buffer.
 */
export function buildCbgrPromotionEdits(
  source: string,
  entries: readonly CbgrRefEntry[],
): { from: number; to: number; insert: string }[] {
  const candidates = entries
    .filter(e => e.promotable && e.replacement !== null && e.to_offset > e.from_offset)
    .map(e => ({
      from: byteOffsetToUtf16(source, e.from_offset),
      to: byteOffsetToUtf16(source, e.to_offset),
      insert: e.replacement!,
    }))
    .filter(edit => edit.from >= 0 && edit.to <= source.length && source.slice(edit.from, edit.to).startsWith('&'))
    .sort((a, b) => a.from - b.from);

  // Drop overlapping spans defensively; CodeMirror accepts sorted non-overlapping edits.
  const clean: { from: number; to: number; insert: string }[] = [];
  let lastEnd = -1;
  for (const edit of candidates) {
    if (edit.from < lastEnd) continue;
    clean.push(edit);
    lastEnd = edit.to;
  }
  return clean;
}

/**
 * Aggregate per-line CBGR gutter badges, prioritizing promotable Tier-0 sites
 * first, then Tier-2 unsafe, then Tier-0 managed, then Tier-1 checked.
 */
export function buildCbgrGutterBadges(report: CbgrHeatmapReport): CbgrGutterBadge[] {
  if (!report.parsed || report.refs.length === 0) return [];
  const byLine = new Map<number, CbgrRefEntry[]>();
  for (const ref of report.refs) {
    const bucket = byLine.get(ref.line) ?? [];
    bucket.push(ref);
    byLine.set(ref.line, bucket);
  }
  const priority = (r: CbgrRefEntry) =>
    r.promotable ? 4 : r.tier === 2 ? 3 : r.tier === 0 ? 2 : 1;

  const badges: CbgrGutterBadge[] = [];
  for (const [line, list] of byLine) {
    const primary = [...list].sort((a, b) => priority(b) - priority(a))[0];
    const title = list
      .map(r => `${r.sigil} (${r.tier_label}${r.promotable ? ' · promotable → &checked' : ''}): ${r.reason}`)
      .join('\n');
    badges.push({
      line,
      tier: primary.tier,
      promotable: primary.promotable,
      title,
    });
  }
  return badges.sort((a, b) => a.line - b.line);
}

/**
 * Toggle a 1-based line number in a sorted deduplicated breakpoint list.
 */
export function toggleBreakpointLine(lines: readonly number[], line: number): number[] {
  if (!Number.isInteger(line) || line < 1) return [...lines];
  const next = new Set(lines);
  if (next.has(line)) next.delete(line);
  else next.add(line);
  return [...next].sort((a, b) => a - b);
}
