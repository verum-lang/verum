/**
 * Pure LSP decoders for Verum Studio Wave 3:
 * - `textDocument/semanticTokens/full` delta decoding (matches `verum_lsp/src/semantic_tokens.rs` legend)
 * - `textDocument/inlayHint` full-document range and inline annotations
 * - `textDocument/foldingRange` line-range mapping
 * - `textDocument/signatureHelp` activeParameter slicing
 */

import { sourcePositions, type Range } from './language.ts';

export type InlayHintBadge = {
  offset: number;
  label: string;
  paddingLeft?: boolean;
  paddingRight?: boolean;
  tooltip?: string;
};

export function documentRange(source: string): Range {
  // The host rejects a synthetic line beyond EOF, even with column zero.
  return { start: { line: 0, character: 0 }, end: sourcePositions(source).position(source.length) };
}

export function decodeInlayHints(source: string, result: unknown): InlayHintBadge[] {
  if (!Array.isArray(result) || !result.length) return [];
  const positions = sourcePositions(source);
  const badges: InlayHintBadge[] = [];
  for (const item of result) {
    if (!item?.position) continue;
    // Clamping a bad position could attach the hint to a different expression.
    const offset = positions.offset(item.position.line, item.position.character);
    if (offset === null) continue;
    const raw: unknown = item.label;
    const label = typeof raw === 'string' ? raw :
      Array.isArray(raw) && raw.every(part => typeof part?.value === 'string')
        ? raw.map(part => part.value).join('') : '';
    if (!label) continue;
    const tooltip = typeof item.tooltip === 'string' ? item.tooltip : item.tooltip?.value;
    badges.push({ offset, label, paddingLeft: item.paddingLeft === true, paddingRight: item.paddingRight === true,
      tooltip: typeof tooltip === 'string' ? tooltip : undefined });
  }
  return badges;
}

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
  modifiers: readonly string[];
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
): SemanticTokenSpan[] {
  if (!data || data.length < 5) return [];
  const positions = sourcePositions(source);
  const spans: SemanticTokenSpan[] = [];
  const roles = new Map<number, Pick<SemanticTokenSpan, 'modifiers' | 'className'>>();
  const mask = (1 << SEMANTIC_TOKEN_MODIFIERS.length) - 1;
  let line = 0;
  let col = 0;

  // Each non-overlapping token consumes at least one UTF-16 unit. Bound
  // the work by the document itself, never by a fixed prefix of the file.
  let previousEnd = 0;
  const limit = Math.min(data.length, source.length * 5);
  for (let i = 0; i + 4 < limit; i += 5) {
    const deltaLine = data[i];
    const deltaStart = data[i + 1];
    const length = data[i + 2];
    const typeIdx = data[i + 3];
    const modBits = data[i + 4];
    // Without valid deltas all following positions are unknowable.
    if (!Number.isSafeInteger(deltaLine) || !Number.isSafeInteger(deltaStart) || deltaLine < 0 || deltaStart < 0) break;
    line += deltaLine;
    col = deltaLine === 0 ? col + deltaStart : deltaStart;
    if (!Number.isSafeInteger(length) || length <= 0 || !Number.isInteger(typeIdx) ||
        !Number.isInteger(modBits) || modBits < 0 || modBits > 0x7fffffff) continue;
    const tokenType = SEMANTIC_TOKEN_TYPES[typeIdx];
    if (!tokenType) continue;
    const from = positions.offset(line, col), to = positions.offset(line, col + length);
    if (from === null || to === null || from < previousEnd) continue;
    previousEnd = to;

    const isLexicalOnly =
      tokenType === 'keyword' ||
      tokenType === 'comment' ||
      tokenType === 'string' ||
      tokenType === 'number' ||
      tokenType === 'operator';
    const bits = modBits & mask;
    if (isLexicalOnly && bits === 0) continue;

    // A large script generally uses only a few distinct type/modifier pairs.
    const key = typeIdx * (mask + 1) + bits;
    let role = roles.get(key);
    if (!role) {
      const modifiers: string[] = [];
      for (let bit = 0; bit < SEMANTIC_TOKEN_MODIFIERS.length; bit++) {
        if ((modBits & (1 << bit)) !== 0) modifiers.push(SEMANTIC_TOKEN_MODIFIERS[bit]);
      }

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
      role = { modifiers, className: classes.join(' ') };
      roles.set(key, role);
    }
    spans.push({ from, to, tokenType, modifiers: role.modifiers, className: role.className });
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
