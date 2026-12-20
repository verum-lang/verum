/**
 * Pure LSP decoders for Verum Studio Wave 3:
 * - `textDocument/semanticTokens/full` delta decoding (matches `verum_lsp/src/semantic_tokens.rs` legend)
 * - `textDocument/foldingRange` line-range mapping
 * - `textDocument/signatureHelp` activeParameter slicing
 */

export const SEMANTIC_TOKEN_TYPES = [
  'namespace',
  'type',
  'class',
  'enum',
  'interface',
  'struct',
  'typeParameter',
  'parameter',
  'variable',
  'property',
  'enumMember',
  'event',
  'function',
  'method',
  'macro',
  'keyword',
  'modifier',
  'comment',
  'string',
  'number',
  'regexp',
  'operator',
  'decorator',
] as const;

export const SEMANTIC_TOKEN_MODIFIERS = [
  'declaration',
  'definition',
  'readonly',
  'static',
  'deprecated',
  'abstract',
  'async',
  'modification',
  'documentation',
  'defaultLibrary',
  'unsafe',
  'checked',
] as const;

export type SemanticTokenSpan = {
  from: number;
  to: number;
  tokenType: string;
  modifiers: string[];
  className: string;
};

export type LspFoldingRange = {
  startLine: number;
  startCharacter?: number;
  endLine: number;
  endCharacter?: number;
  kind?: string;
};

export type SignatureParamInfo = {
  label: string | [number, number];
  documentation?: string | { value: string };
};

export type SignatureInfo = {
  label: string;
  documentation?: string | { value: string };
  parameters?: SignatureParamInfo[];
};

export type SignatureLabelParts = {
  before: string;
  active: string;
  after: string;
  paramDoc: string | null;
};

function computeLineStarts(source: string): number[] {
  const starts = [0];
  for (let i = 0; i < source.length; i++) {
    if (source.charCodeAt(i) === 10) starts.push(i + 1);
  }
  return starts;
}

/**
 * Decode an LSP delta-encoded `data: number[]` array (5-tuples:
 * `[deltaLine, deltaStart, length, tokenType, tokenModifiers]`) into sorted
 * character-offset spans with CSS classes (`cm-sem-<type> cm-sem-mod-<mod>`).
 *
 * Skips lexical-only categories (`keyword`, `comment`, `string`, `number`, `operator`)
 * unless they carry a semantic modifier (e.g. `checked`, `unsafe`, `deprecated`, `async`),
 * keeping CodeMirror's instant lexical styling crisp while layering rich compiler semantics.
 */
export function decodeSemanticTokens(
  source: string,
  data: readonly number[] | null | undefined,
  maxTokens = 8192,
): SemanticTokenSpan[] {
  if (!data || data.length < 5) return [];
  const lineStarts = computeLineStarts(source);
  const spans: SemanticTokenSpan[] = [];
  let line = 0;
  let col = 0;

  const limit = Math.min(data.length - (data.length % 5), maxTokens * 5);
  for (let i = 0; i < limit; i += 5) {
    const deltaLine = data[i];
    const deltaStart = data[i + 1];
    const length = data[i + 2];
    const typeIdx = data[i + 3];
    const modBits = data[i + 4];
    if (deltaLine < 0 || deltaStart < 0 || length <= 0) continue;

    line += deltaLine;
    col = deltaLine === 0 ? col + deltaStart : deltaStart;
    if (line >= lineStarts.length) break;

    const lineFrom = lineStarts[line];
    const lineEnd = line + 1 < lineStarts.length ? lineStarts[line + 1] - 1 : source.length;
    const from = Math.min(lineFrom + col, source.length);
    const to = Math.min(from + length, Math.max(from, lineEnd));
    if (to <= from) continue;

    const tokenType = SEMANTIC_TOKEN_TYPES[typeIdx] ?? 'variable';
    const modifiers: string[] = [];
    for (let bit = 0; bit < SEMANTIC_TOKEN_MODIFIERS.length; bit++) {
      if ((modBits & (1 << bit)) !== 0) modifiers.push(SEMANTIC_TOKEN_MODIFIERS[bit]);
    }

    const isLexicalOnly =
      tokenType === 'keyword' ||
      tokenType === 'comment' ||
      tokenType === 'string' ||
      tokenType === 'number' ||
      tokenType === 'operator';
    if (isLexicalOnly && modifiers.length === 0) continue;

    const classes = [`cm-sem-${tokenType}`];
    for (const mod of modifiers) {
      if (
        mod === 'checked' ||
        mod === 'unsafe' ||
        mod === 'deprecated' ||
        mod === 'readonly' ||
        mod === 'async' ||
        mod === 'declaration'
      ) {
        classes.push(`cm-sem-mod-${mod}`);
      }
    }
    spans.push({ from, to, tokenType, modifiers, className: classes.join(' ') });
  }
  return spans;
}

/**
 * Map LSP 0-based `FoldingRange` items to 1-based line-numbered ranges usable by
 * CodeMirror's `foldService`.
 */
export function indexFoldingRanges(
  ranges: readonly LspFoldingRange[] | null | undefined,
): Map<number, number> {
  const byStartLine = new Map<number, number>();
  if (!ranges) return byStartLine;
  for (const r of ranges) {
    if (!Number.isInteger(r.startLine) || !Number.isInteger(r.endLine)) continue;
    if (r.endLine <= r.startLine) continue;
    const start1 = r.startLine + 1;
    const end1 = r.endLine + 1;
    const existing = byStartLine.get(start1);
    if (existing === undefined || end1 > existing) {
      byStartLine.set(start1, end1);
    }
  }
  return byStartLine;
}

/**
 * Split a `SignatureInformation` label around its `activeParameter` for highlighted
 * tooltip rendering. Supports both `[start, end]` UTF-16 offset tuples and string labels.
 */
export function formatSignatureParts(
  sig: SignatureInfo,
  activeParameter: number | undefined,
): SignatureLabelParts {
  const params = sig.parameters;
  if (!params || !params.length || activeParameter === undefined || activeParameter < 0 || activeParameter >= params.length) {
    return { before: sig.label, active: '', after: '', paramDoc: null };
  }
  const param = params[activeParameter];
  const rawDoc = param.documentation;
  const paramDoc = typeof rawDoc === 'string' ? rawDoc : rawDoc?.value ?? null;
  if (Array.isArray(param.label)) {
    const [start, end] = param.label;
    if (start >= 0 && end > start && end <= sig.label.length) {
      return {
        before: sig.label.slice(0, start),
        active: sig.label.slice(start, end),
        after: sig.label.slice(end),
        paramDoc,
      };
    }
  } else if (typeof param.label === 'string' && param.label.length > 0) {
    const idx = sig.label.indexOf(param.label);
    if (idx !== -1) {
      return {
        before: sig.label.slice(0, idx),
        active: param.label,
        after: sig.label.slice(idx + param.label.length),
        paramDoc,
      };
    }
  }
  return { before: sig.label, active: '', after: '', paramDoc };
}
